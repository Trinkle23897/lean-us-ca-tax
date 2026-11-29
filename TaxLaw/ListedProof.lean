import TaxLaw.ListedRule
import Lean
namespace TaxLaw.Lists
open Lean Meta Elab Term

-- Re-express the operations in a worksheet theorem at the precise
-- checked positions of an actual list. The output of this elaborator
-- is a proposition. The original theorem must prove it in the kernel.
-- Coverage of this rewriting is local to calls to 'Lists.read'.
elab "as_listed " rule:ident " [" mappings:term,* "]" : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo rule
  let info ← getConstInfo name
  unless info.isTheorem do throwError "Expected a worksheet theorem"
  let mut terms := #[]
  for m in mappings.getElems do
    let v ← elabTerm m none
    synthesizeSyntheticMVarsNoPostponing
    let expr ← instantiateMVars v
    unless expr.isAppOfArity ``Mark.read 2 do throwError "Expected a marked position"
    let op := mkApp (mkConst ``Mark.op) expr.appFn!.appArg!
    let ps := mkApp2 (mkConst ``Mark.indices) expr.appFn!.appArg! expr.appArg!
    terms := terms.push (op,ps,expr)
  let checked := terms
  let changed ← transform info.type (post := fun e => do
    if !(e.isAppOfArity ``Lists.read 3) then return .done e
    let args := e.getAppArgs
    for (op,ps,replacement) in checked do
      if (← isDefEq op args[0]!) && (← isDefEq ps args[1]!) then
        return .done (mkApp replacement args[2]!)
    throwError "Worksheet operations do not match printed operand positions")
  unless changed != info.type && !(changed.getUsedConstants.contains ``Lists.read) do
    throwError "The theorem still has an unbound computation"
  for (_,_,expr) in checked do
    unless changed.getUsedConstants.contains expr.appFn!.appArg!.constName! do
      throwError "Unused list"
  return changed
end TaxLaw.Lists
