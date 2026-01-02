use log::{warn, trace};
use once_cell::sync::OnceCell;
use std::collections::BTreeMap as Map;
use std::collections::BTreeSet as Set;
use std::fmt::{Debug, Display};
use std::fs::File;
use std::io::BufRead;
use std::sync::RwLock;
use regex::Regex;
use logic_form::{Var, Lit, LitVec, Lemma};

#[derive(Clone)]
pub enum VarType {
    Input,
    Latch,
    Wire,
}

impl VarType {
    fn from_str(s: &str) -> Self {
        match s {
            "input" => VarType::Input,
            "latch" => VarType::Latch,
            "invlatch" => VarType::Latch, // treat invlatch as latch
            "wire" => VarType::Wire,
            _ => panic!("Unknown variable type: {}", s),
        }
    }
}

#[derive(Clone)]
pub struct VarInfo {
    pub node_type: VarType,
    pub id: usize,
    pub index: usize,
    pub name: String,
    pub is_vector: bool,
    pub width: usize,
}

impl Debug for VarInfo {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.is_vector || self.index > 0 {
            write!(f, "{}[{}]", self.name, self.index)
        } else {
            write!(f, "{}", self.name)
        }
    }
}

pub struct Var2Name {
    vars: Map<usize, VarInfo>,
    refine_inv: Map<usize, usize>,
}

impl Var2Name {
    fn flush_is_vector(vars: &mut Map<usize, VarInfo>) {
        let mut cnt = Map::<String, usize>::new();
        for (_, var) in vars.iter() {
            let count = cnt.entry(var.name.clone()).or_insert(var.index);
            if var.index + 1 > *count {
                *count = var.index + 1;
            }
        }
        for (_, var) in vars.iter_mut() {
            if let Some(count) = cnt.get(&var.name) {
                var.is_vector = *count > 1;
                var.width = *count;
            }
        }
    }

    fn get_num_of_input_latch(filename: &str) -> (usize, usize) {
        let file = File::open(filename).unwrap();
        let mut reader = std::io::BufReader::new(file);
        let mut line = String::new();
        reader.read_line(&mut line).unwrap();
        let parts: Vec<&str> = line.trim().split_whitespace().collect();
        assert!(parts.len() >= 6, "Invalid first line format: {}", line);
        let input_count = parts[2].parse::<usize>().unwrap();
        let latch_count = parts[3].parse::<usize>().unwrap();
        return (input_count, latch_count);
    }

    fn collect_vars(map_filename: &str) -> Vec<VarInfo> {
        let mut vars = Vec::new();
        let file = File::open(map_filename).unwrap();
        let mut reader = std::io::BufReader::new(file);
        let mut line = String::new();
        while reader.read_line(&mut line).unwrap() > 0 {
            let parts: Vec<&str> = line.trim().split_whitespace().collect();
            if parts.len() == 4 {
                vars.push(VarInfo {
                    node_type: VarType::from_str(&parts[0].to_string()),
                    id: parts[1].parse().unwrap(),
                    index: parts[2].parse().unwrap(),
                    name: parts[3].to_string(),
                    is_vector: false,
                    width: 1,
                });
            } else if !(parts.len() == 2 && parts[0] == "ninitff") {
                panic!("Invalid line format: {}", line);
            }
            line.clear();
        }
        return vars;
    }

    pub fn new(map_filename: &str, aig_filename: &str, refine_inv: Map<usize, usize>) -> Self {
        let (input_count, latch_count) = Self::get_num_of_input_latch(aig_filename);
        let vars_vec = Self::collect_vars(map_filename);
        let calc_node_id = |var: &VarInfo| match var.node_type {
            VarType::Input => 1 + var.id,
            VarType::Latch => 1 + input_count + var.id,
            VarType::Wire => 1 + input_count + latch_count + var.id,
        };
        // [TODO-SHD] Remove unnecessary patterns
        let avoid_patterns = vec![
            Regex::new(r"uf_").unwrap(),
            Regex::new(r"_GEN").unwrap(),
            Regex::new(r"debug").unwrap(),
            Regex::new(r"R(\d+)_data").unwrap(),
        ];
        let mut vars_map: Map<usize, VarInfo> = Map::new();
        for var in vars_vec {
            let id = calc_node_id(&var);
            match vars_map.get_mut(&id) {
                None => {
                    vars_map.insert(id, var);
                }
                Some(existing_var) => {
                    let keep_old = |name1: &String, name2: &String| {
                        for pattern in &avoid_patterns {
                            let has1 = pattern.is_match(name1);
                            let has2 = pattern.is_match(name2);
                            if has1 ^ has2 {
                                return !has1 && has2;
                            }
                        }
                        if name1.len() == name2.len() {
                            return name1 < name2;
                        }
                        return name1.len() < name2.len();
                    };

                    if !keep_old(&existing_var.name, &var.name) {
                        existing_var.name = var.name;
                        existing_var.index = var.index;
                    }
                }
            }
        }
        Self::flush_is_vector(&mut vars_map);
        trace!("VarMaps: {:?}", vars_map);
        return Var2Name {
            vars: vars_map,
            refine_inv,
        };
    }
    pub fn get_name(&self, var: Var) -> String {
        let orig_var = self.refine_inv.get(&(var.0 as usize)).unwrap();
        match self.vars.get(orig_var) {
            None => format!("{}", orig_var),
            Some(var_info) => format!("{:?}", var_info),
        }
    }
    pub fn get(&self, var: Var) -> Option<VarInfo> {
        let orig_var = self.refine_inv.get(&(var.0 as usize)).unwrap();
        match self.vars.get(orig_var) {
            None => None,
            Some(var_info) => Some(var_info.clone()),
        }
    }
}

static _VAR2NAME: OnceCell<RwLock<Var2Name>> = OnceCell::new();

pub fn init_var2name(map_filename: &str, aig_filename: &str, refine_inv: Map<usize, usize>) {
    let _ = _VAR2NAME.set(RwLock::new(Var2Name::new(map_filename, aig_filename, refine_inv)));
}

pub fn var2name(var: Var) -> String {
    return match _VAR2NAME.get() {
        Some(var2name) => var2name.read().unwrap().get_name(var),
        None => var.to_string(),
    };
}

pub fn var2info(var: Var) -> Option<VarInfo> {
    return match _VAR2NAME.get() {
        Some(var2name) => var2name.read().unwrap().get(var),
        None => None,
    };
}

pub struct HumVar(pub Var);

impl HumVar {
    #[inline]
    fn fmt_common(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", var2name(self.0))
    }
}
impl Display for HumVar {
    #[inline]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.fmt_common(f)
    }
}
impl Debug for HumVar {
    #[inline]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.fmt_common(f)
    }
}

pub struct HumLit(pub Lit);

impl HumLit {
    #[inline]
    fn fmt_common(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.0.polarity() {
            write!(f, "{}=1", HumVar(self.0.var()))
        } else {
            write!(f, "{}=0", HumVar(self.0.var()))
        }
    }
}
impl Display for HumLit {
    #[inline]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.fmt_common(f)
    }
}
impl Debug for HumLit {
    #[inline]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.fmt_common(f)
    }
}

pub struct HumLitVec {
    cube: LitVec,
    agg: bool,
}

impl From<&LitVec> for HumLitVec {
    fn from(lits: &LitVec) -> Self {
        Self {
            cube: lits.clone(),
            agg: true,
        }
    }
}
impl From<&Lemma> for HumLitVec {
    fn from(lemma: &Lemma) -> Self {
        HumLitVec {
            cube: lemma.cube().clone(),
            agg: true,
        }
    }
}
impl HumLitVec {
    #[inline]
    fn fmt_common(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.agg {
            write!(f, "[")?;
            let mut first = true;
            let mut var_kv = Map::<String, Set<(usize, bool)>>::new();
            for lit in self.cube.iter() {
                let val = lit.polarity();
                let var = lit.var();
                let var_info = var2info(var);
                if let Some(var_info) = var_info {
                    let entry = var_kv.entry(var_info.name.clone()).or_insert(Set::new());
                    assert!(entry.iter().find(|(idx, _)| *idx == var_info.index).is_none(), "Duplicate literal for variable {}[{}]", var_info.name, var_info.index);
                    entry.insert((var_info.index, val));
                } else {
                    warn!("Variable info not found for variable {}", var.0);
                    if !first {
                        write!(f, ", ")?;
                    }
                    first = false;
                    write!(f, "<{}>={}", var.0, if val { "1" } else { "0" })?;
                }
            }
            for (name, kv) in var_kv.iter() {
                if !first {
                    write!(f, ", ")?;
                }
                first = false;

                assert!(kv.len() > 0);
                let idx_min = kv.iter().map(|(idx, _)| *idx).min().unwrap();
                let idx_max = kv.iter().map(|(idx, _)| *idx).max().unwrap();
                write!(f, "{}[{}:{}]=", name, idx_max, idx_min)?;
                let mut last = idx_max + 1;
                for (idx, val) in kv.iter().rev() {
                    for _ in (idx + 1)..last {
                        write!(f, "x")?;
                    }
                    write!(f, "{}", if *val { "1" } else { "0" })?;
                    last = *idx;
                }
            }
            write!(f, "]")
        } else {
            let lits: Vec<String> = self.cube.iter().map(|l| format!("{}", HumLit(*l))).collect();
            write!(f, "[{}]", lits.join(", "))
        }
    }
}
impl Display for HumLitVec {
    #[inline]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.fmt_common(f)
    }
}
impl Debug for HumLitVec {
    #[inline]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.fmt_common(f)
    }
}
