import Lean
import Lean.Replay

/- Standalone audit. No proof module imports this file. -/
open Lean

private def modules : Array Name :=
  #[`C27Core, `C27AuxLiou, `C27AuxPeriodBase, `C27AuxPeriod, `Riesz]

private abbrev Declarations := Std.HashMap Name ConstantInfo

-- Lean can generate the same equation theorem in more than one module.
private def sameTheorem (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo x, .thmInfo y =>
    x.type == y.type && x.levelParams == y.levelParams && x.all == y.all && x.value == y.value
  | _, _ => false

private def collectProject (env : Environment) : IO Declarations := do
  let mut own : Declarations := {}
  for m in modules do
    let some i := env.getModuleIdx? m | throw <| IO.userError s!"Missing module {m}"
    let data := env.header.moduleData[i.toNat]!
    unless !data.constants.isEmpty && data.constNames == data.constants.map (·.name) do
      throw <| IO.userError s!"Incomplete declaration list for {m}"
    for ci in data.constants do
      let n := ci.name
      if let some prev := own[n]? then
        unless sameTheorem prev ci do throw <| IO.userError s!"Conflicting definitions of {n}"
        IO.println s!"Identical theorem repeated in {m}: {n}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom {n}"
      own := own.insert n ci
  return own

private def checkDependencies (env : Environment) (own : Declarations) : IO Unit := do
  let mut todo : Array Name := #[]
  for (n, ci) in own do
    if ci.isUnsafe then throw <| IO.userError s!"Unsafe declaration {n}"
    if ci.isPartial then
      let some parent := Compiler.isUnsafeRecName? n | throw <| IO.userError s!"Partial declaration {n}"
      let some (.defnInfo d) := own[parent]? | throw <| IO.userError s!"No definition for {n}"
      unless d.safety == .safe do throw <| IO.userError s!"Unexpected compiler helper {n}"
      IO.println s!"Compiler helper excluded from roots: {n}"
    else
      todo := todo.push n
  IO.println s!"modules={modules.size} declarations={own.size} roots={todo.size} helpers={own.size - todo.size}"
  let mut seen : Std.HashSet Name := {}
  let mut reached : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := own[n]? <|> env.find? n | throw <| IO.userError s!"Unresolved dependency {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial dependency {n}"
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      reached := reached.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
    if let .recInfo recursor := ci then
      for rule in recursor.rules do
        for dep in rule.rhs.getUsedConstants do
          unless seen.contains dep do todo := todo.push dep
  IO.println s!"closure={seen.size} axioms={reached.toList} unsafeOrPartialDependencies=0"
  (← IO.getStdout).flush

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `Riesz}] {} fun original => do
    let own ← collectProject original
    checkDependencies original own
    Lean.withImportModules #[{module := `Mathlib}] {} fun baseline => do
      for (n, ci) in own do
        if let some prev := baseline.find? n then
          unless sameTheorem prev ci do throw <| IO.userError s!"Baseline conflict for {n}"
      let checked ← baseline.replay own
      for (n, ci) in own do
        unless ci.isPartial || (checked.toKernelEnv.find? n).isSome do
          throw <| IO.userError s!"Missing after replay: {n}"
      IO.println "REPLAY_OK missed=0"
