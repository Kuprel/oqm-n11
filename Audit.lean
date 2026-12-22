import N11

/- Include private declarations and generated helpers in every project module. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut nDecls := 0
  let mut nTheorems := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`N11).isPrefixOf mod.module do continue
    IO.println s!"auditing {mod.module}"
    for n in data.constNames, ci in data.constants do
      nDecls := nDecls + 1
      if ci.isTheorem then nTheorems := nTheorems + 1
      if let .axiomInfo _ := ci then throwError "New axiom {n}"
      for ax in ← collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{n} depends on {ax}"
  if nTheorems == 0 then throwError "No project theorems found"
  IO.println s!"Checked {nDecls} declarations, including {nTheorems} theorems."
