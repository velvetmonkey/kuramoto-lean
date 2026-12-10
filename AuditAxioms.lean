import Kuramoto
import Lean

open Lean Elab Command

-- Check the compiled environment, including private and generated declarations.
run_cmd do
  let env ← getEnv
  let mut checked := 0
  for idx in [:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[idx]!.toString
    unless moduleName == "Kuramoto" || moduleName.startsWith "Kuramoto." do
      continue
    for name in env.header.moduleData[idx]!.constNames do
      checked := checked + 1
      for ax in (← collectAxioms name) do
        unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
          throwError "Project declaration {name} depends on forbidden constant {ax}"
  if checked == 0 then
    throwError "Axiom audit found no project declarations"
  logInfo m!"Axiom audit passed for {checked} project declarations"
