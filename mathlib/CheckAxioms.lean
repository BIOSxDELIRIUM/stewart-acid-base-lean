import Lean
import StewartEquilibrium
import ExtendedTheorems
import SensitivityTheorems
import Certificates
open Lean Elab Command

/-- Fails (elaboration error) if any module listed declares its own axiom, or if any theorem
declared in it depends on an axiom outside the allowed list (`sorryAx` and
`Lean.ofReduceBool`, i.e. `sorry` and `native_decide`, are never allowed). -/
syntax (name := checkAxioms) "#check_axioms " "[" ident,* "]" ident* : command

@[command_elab checkAxioms] def elabCheckAxioms : CommandElab := fun stx => do
  let allowed : List Name := (stx[2].getSepArgs.map (·.getId)).toList
  let env ← getEnv
  let mut problems : Array String := #[]
  let mut total : Nat := 0
  for mstx in stx[4].getArgs do
    let m := mstx.getId
    let some idx := env.getModuleIdx? m | throwError "module {m} is not imported"
    let mut thms : Nat := 0
    let mut seen : Array Name := #[]
    for (n, ci) in env.constants.map₁.toList do
      if env.getModuleIdxFor? n == some idx then
        match ci with
        | .axiomInfo _ => problems := problems.push s!"{m}: declares axiom {n}"
        | .thmInfo _ =>
          if !n.isInternal then
            thms := thms + 1
            for a in (← collectAxioms n) do
              if !allowed.contains a then
                problems := problems.push s!"{m}: {n} uses axiom {a}"
              if !seen.contains a then seen := seen.push a
        | _ => pure ()
    total := total + thms
    logInfo m!"{m}: {thms} theorem constants, axioms used: {seen}"
  if problems.isEmpty then
    logInfo m!"AXIOM_CHECK_PASS total_theorem_constants={total}"
  else
    throwError "AXIOM_CHECK_FAIL\n{"\n".intercalate problems.toList}"

#check_axioms [propext, Classical.choice, Quot.sound] StewartEquilibrium ExtendedTheorems SensitivityTheorems Certificates
