import TaxLaw.MarketEntries
import TaxLaw.SettlementDiscount

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

abbrev FactoredRights := SpecialTransfers.Settlement
abbrev SettlementTaxes := SpecialTransfers.Invoice
def assessedRights (x : FactoredRights) := (SpecialTransfers.assess x).toOption

def acquiredDamagesRows (x : FactoredRights) : TradeRows :=
  let reached := SpecialTransfers.factoring x
  let effective := SpecialTransfers.protectedBefore x
  let order (p : SpecialTransfers.Findings → Bool) :=
    traceIf (x.approval.any p) "Order finding"
  let court (home : Bool) := order fun f =>
    match f.authority with
    | .court _ _ _ _ => SpecialTransfers.competent f && f.payeeStateHasQualifyingAct == home
    | _ => false
  let agency := order fun f =>
    match f.authority with
    | .underlyingAdministrator exclusive => exclusive
    | _ => false
  let protectedTax := valueIf (reached && effective) 0
  let term (b : Bool) := traceIf b "Within settlement definition"

  [[ratioIf reached (SpecialTransfers.owed x) 100],
   [protectedTax],
   [order (·.final)],
   [order (fun f => f.noContraventionOfLawOrOrder && f.bestInterestsIncludingDependents)],
   [order (·.noContraventionOfLawOrOrder)],
   [order (·.bestInterestsIncludingDependents)],
   [order SpecialTransfers.competent],
   [court true, court false],
   [agency],
   [court true, court false],
   [court true],
   [court false],
   [court true, court false],
   [court true, court false],
   [court false],
   [protectedTax],
   [term reached],
   [term x.periodicDamagesSuitOrAgreement104a2OrCompensationAgreement104a1],
   [term x.periodicDamagesSuitOrAgreement104a2OrCompensationAgreement104a1],
   [checkIf x.periodicDamagesSuitOrAgreement104a2OrCompensationAgreement104a1 "Periodic damages under 104(a)(2) or compensation under 104(a)(1)"],
   [checkIf x.periodicDamagesSuitOrAgreement104a2OrCompensationAgreement104a1 "Periodic damages under 104(a)(2) or compensation under 104(a)(1)"],
   [term x.periodicUnder130c2AB],
   [term x.periodicUnder130c2AB],
   [term x.payorPartyOrQualifiedAssignee],
   [term reached],
   [term reached],
   [valueIf (!reached) 0],
   [valueIf (x.creationOrPerfectionBlanketWithInsuredDepository && !x.redirectedOrEnforced) 0],
   [valueIf x.subsequentTransferFollowingFactoring 0],
   [valueIf reached (x.totalUndiscountedDollars-x.paidToSellerDollars : Nat)],
   [valueIf reached x.totalUndiscountedDollars],
   [valueIf reached x.paidToSellerDollars],
   [agency],
   [traceIf reached "Include Puerto Rico and US possessions"],
   [traceIf (reached && x.underlyingTaxesSatisfiedAtOriginalSettlement) "Preserve original settlement treatment"],
   [traceIf reached "Payer excepted from 3405 withholding"]]

theorem later_order_fails :
    SpecialTransfers.owed (SpecialTransfers.acquiredRights false false) = 1000000 ∧
    SpecialTransfers.owed (SpecialTransfers.acquiredRights true false) = 0 ∧
    SpecialTransfers.owed (SpecialTransfers.acquiredRights false true) = 0 := by decide +kernel

def assignedDamagesCalcRule (k : String) (x : FactoredRights) : Option (Resolution SettlementTaxes) := do
  guard (["US:5891"].contains k)
  let r ← assessedRights x
  return .onlyWhen true r r

theorem assignedDamagesCalc_exact (k : String) (x : FactoredRights) (r : SettlementTaxes) :
    resolve (assignedDamagesCalcRule k) x = some r ↔ permits (assignedDamagesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive DamagesQuestion where
  | acquiredDamages (facts : FactoredRights)
  deriving Repr, ToJson, FromJson

def assignedDamagesPlan : DamagesQuestion → Plan TradeEffect
  | .acquiredDamages x => ⟨"US:5891",acquiredDamagesRows x⟩

abbrev assignedDamagesRule := readPlan assignedDamagesPlan
theorem assignedDamages_cases (k : String) (x : DamagesQuestion) (v : Judgments TradeEffect) :
    resolve (assignedDamagesRule k) x = some v ↔ permits (assignedDamagesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
