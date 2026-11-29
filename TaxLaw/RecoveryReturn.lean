import TaxLaw.InsuranceClaims
namespace TaxLaw.Rebuilding
open Lean
open California
-- Basic property tax is a bill estimate. It must not be added to
-- Schedule A as paid tax. Only the income gain enters the returns.
def addGain (x : Personal.Input) (us ca : Nat) : Personal.Input :=
  let h := x.base.household
  let c := x.base.california
  let adj := c.adjustments
  let after := {adj with
    otherAdditions := adj.otherAdditions + (ca-us),
    otherSubtractions := adj.otherSubtractions + (us-ca)}
  {x with base := {x.base with household := {h with longTermGains := h.longTermGains + us},
                               california := {c with adjustments := after}}}

theorem state_difference (x : Personal.Input) (u c : Nat) :
    let h := addGain x u c
    let a := x.base.california.adjustments
    let b := h.base.california.adjustments
    h.base.household.longTermGains = x.base.household.longTermGains + u ∧
    (u:Int) + b.otherAdditions-b.otherSubtractions = (c:Int)+a.otherAdditions-a.otherSubtractions ∧
    h.base.california.items.propertyPaid = x.base.california.items.propertyPaid := by
  simp [addGain]; omega

structure Family where
  before : Personal.Input
  damaged : Policy
  residenceInSameCounty : Option Conditional.SameCounty
  longTermPersonalGainOnlyNoPriorDeductionOrOtherBasisChange : Bool
  deriving Repr, FromJson, ToJson

structure Filed where
  insurance : Statement
  federalNewHomeTaxBasis : Nat
  californiaNewHomeTaxBasis : Nat
  replacementPropertyTax : Option Conditional.TransferResult
  owner : Personal.Output
  deriving Repr, ToJson

def consistentHome (o : Owner) (p : Policy) (b : Purchase) (x : Family) :=
  let h := x.before.base.household
  (h.filing == .single || h.filing == .mfj) &&
    (h.filing == .mfj) == o.jointWithIdenticalOwnershipUseAndEligibility &&
    !x.before.base.california.residence.source?.isSome && x.before.investment.isNone &&
    x.before.casualties?.isNone && x.before.option.isNone && x.before.otherFederalAMTGains == {} &&
    0 ≤ h.shortTermGains && 0 ≤ h.longTermGains &&
    (ISO.afterMonths o.acquired 12).stamp < p.destroyed.stamp &&
    p.scheduledItems.isEmpty && b.purpose == .replacementHome && b.purchasedToReplaceCostBasis &&
    b.purchasedOrBuiltBy.valid2025 && b.purchasedOrBuiltBy.stamp > p.destroyed.stamp &&
    x.longTermPersonalGainOnlyNoPriorDeductionOrOtherBasisChange

def appraise (p : Policy) (b : Purchase) (c : Option Conditional.SameCounty) :
    Except String (Option Conditional.TransferResult) := do
  if let some a := c then
    if a.suffered != p.destroyed || a.acquiredOrCompleted != b.purchasedOrBuiltBy ||
       a.route != .originalPersonsTakeTitle then
      throw "Match dates, property and direct title across insurance, replacement and county ledgers."
    return some (← Conditional.afterFire a)
  else return none

def incomeWithGain (x : Family) :=
  let p := x.damaged
  addGain x.before (settle false p).pooled.currentlyRecognized (settle true p).pooled.currentlyRecognized

def combine (x : Family) : Except String Filed := do
  let p := x.damaged
  let some h := p.mainHomeOwner | throw "This return requires an insured owner."
  let [b] := p.reinvestment | throw "Verify one cash cost-basis purchase of a new residence."
  if !consistentHome h p b x then
    throw "Use one 2025 personal home replacement and consistent resident status. Resolve losses, AMT basis, NIIT and other recoveries first."
  let v ← insurance p
  let property ← appraise p b x.residenceInSameCounty
  let y ← Personal.calculate (incomeWithGain x)
  return ⟨v,b.actualCost-v.federal.pooled.deferred,b.actualCost-v.california.pooled.deferred,property,y⟩

theorem changing_property_quote (x : Family) (q : Option Conditional.SameCounty) :
    incomeWithGain {x with residenceInSameCounty := q} = incomeWithGain x := rfl

def burned (joint governor : Bool) : Family :=
  let h := California.Examples.worker
  let n := if joint then {h with filing := .mfj, spouse := some {age := 36}} else h
  -- A site with a separate complete loss of the dwelling. Values
  -- for both forms of relief independently supplied by the assessor.
  let a := {Conditional.bargain with
    route := .originalPersonsTakeTitle, governorDeclared := governor,
    land := ⟨100000,0,0,false⟩, improvements := ⟨900000,900000,0,false⟩,
    originalCashAtTransfer := 100000,
    portionsOfOneReplacement := [⟨460000,true,.similarGovernmentRestrictions⟩]}
  let base := {Cases.baseline with base := {Cases.baseline.base with household := n}}
  ⟨base,policy joint,some a,true⟩

def changedChoice (separateCA : Bool) : Family :=
  let b := burned false true
  let p := if separateCA then {b.damaged with timelyPermittedSeparateStateElection := some false}
           else {b.damaged with elect1033 := false}
  {b with damaged := p}
end TaxLaw.Rebuilding
