import TaxLaw.MarketEntries
import TaxLaw.ExpatriatedEntity

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure InvertedIssuer where
  acquisition : Examination.Acquisition
  moreThanHalfByMar4 : Bool := false
  partnership : Bool := false
  relatedUSPerson : Bool := false
  acquisitionGain : Nat := 0
  laterRelatedNetOfInventory : Nat := 0
  relatedUnder482 : Bool := false
  related267or707 : Bool := false
  distributive : Nat := 0
  partnerInterestGain : Nat := 0
  individualPartner : Bool := false
  taxBeforeCredits : Nat := 0
  allowed901 : Nat := 0
  otherCredits : Nat := 0
  notification : Option California.Date := none
  priorYearEnd : Option California.Date := none
  deriving Repr,ToJson,FromJson

def adjustedAcquisition (x : InvertedIssuer) : Examination.Acquisition :=
  let a := x.acquisition
  let ordinary := x.acquisitionGain+if x.relatedUnder482 || x.related267or707 then x.laterRelatedNetOfInventory else 0
  {a with
    coveredForeignPlanAndPropertyAcquisition := a.coveredForeignPlanAndPropertyAcquisition && !x.moreThanHalfByMar4
    separateTestedEntityWouldBeExpatriated := a.separateTestedEntityWouldBeExpatriated || x.relatedUSPerson
    inversionGain := if x.partnership then x.distributive+x.partnerInterestGain else ordinary}

structure InversionBill where
  effect : Examination.EntityEffect
  usSource901 : Nat
  reservedTaxCents : Nat
  foreignCredit : Nat
  otherCreditCents : Nat
  noExpirationBefore : Option California.Date
  deriving Repr,DecidableEq,ToJson
def inversionCharges (x : InvertedIssuer) : InversionBill :=
  let a := adjustedAcquisition x
  let e := Examination.effect7874 a
  let gain := if e.taxableAfterFloorIfApplicable.isSome then a.inversionGain else 0
  let floor := gain*(if x.individualPartner && x.partnership then 37 else 21)
  let foreign := min x.allowed901 x.taxBeforeCredits
  let usable := min (100*x.otherCredits) (min (100*x.taxBeforeCredits-floor) (100*(x.taxBeforeCredits-foreign)))
  let earlier := e.acquirer == .surrogate && a.separateTestedEntityWouldBeExpatriated &&
    x.priorYearEnd.any (fun d => d.stamp ≥ a.first.stamp && d.year < a.last.year)
  ⟨e,gain,floor,foreign,usable,if earlier then x.notification.map (fun d => Procedure.months d 36) else none⟩
def reviewInversion (x : InvertedIssuer) : Option InversionBill := do
  guard ((Examination.organization (adjustedAcquisition x)).toOption.isSome &&
    x.priorYearEnd.all (fun d => d.valid && d.month == 12 && d.day == 31) &&
    x.notification.all (fun d => d.valid && d.stamp ≥ x.acquisition.last.stamp))
  return inversionCharges x
def crossHolding (bps : Nat) : InvertedIssuer :=
  {acquisition := Examination.reorganized bps 2023,acquisitionGain := 25000,taxBeforeCredits := 5250,otherCredits := 500}
theorem domestic_ends_surrogacy :
    (inversionCharges (crossHolding 60)).otherCreditCents = 0 ∧
    (inversionCharges (crossHolding 80)).effect.acquirer = .domestic := by decide +kernel

def inversionGainFloorRows (x : InvertedIssuer) : TradeRows :=
  let v := inversionCharges x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let a := adjustedAcquisition x
  let surrogate := v.effect.acquirer == .surrogate
  let active := v.effect.taxableAfterFloorIfApplicable.isSome
  let liable := active && !x.partnership
  let partner := active && x.partnership
  let related := x.related267or707 || x.relatedUnder482

  List.flatten
    [[[valueIf active (v.effect.taxableAfterFloorIfApplicable.getD 0)],
      [ok (surrogate && a.separateTestedEntityWouldBeExpatriated)],
      [ok (surrogate && a.separateTestedEntityWouldBeExpatriated)],
      [ok (surrogate && x.acquisition.separateTestedEntityWouldBeExpatriated)],
      [ok (surrogate && x.relatedUSPerson)],
      [ok surrogate],
      [dateIf (Examination.relevant a) a.last],
      [ok (Examination.voteOrValue a 60)],
      [ok (!x.partnership && Examination.voteOrValue a 60)],
      [ok (x.partnership && Examination.voteOrValue a 60)],
      [ok (!a.substantialGroupBusinessInCountryOfOrganization)],
      [ok x.moreThanHalfByMar4],
      [ok (v.effect.acquirer == .domestic)],
      [ok (v.effect.acquirer == .domestic)],
      [checkIf active "Expanded group uses more than 50 percent"]],
     List.replicate 3 [countIf true a.vote.countedTotal, countIf true a.value.countedTotal],
     [[ok a.coveredForeignPlanAndPropertyAcquisition],
      [ok a.coveredForeignPlanAndPropertyAcquisition],
      [ok x.partnership]],
     List.replicate 3 [checkIf true "Confirm stock adjustments"],
     [[ok active],
      [ok active],
      [dateIf surrogate a.first],
      [day v.effect.endIfAcquirerSurrogate],
      [val active v.usSource901],
      [val liable x.acquisitionGain],
      [val (liable && related) x.laterRelatedNetOfInventory],
      [val (liable && related) x.laterRelatedNetOfInventory],
      [ok related],
      [ok x.related267or707],
      [ok x.relatedUnder482],
      [pay active v.otherCreditCents],
      [val active v.usSource901],
      [pay liable v.reservedTaxCents],
      [val active v.usSource901]],
     List.replicate 3 [val partner v.usSource901],
     [[val partner x.distributive],
      [val partner x.partnerInterestGain],
      [pay partner v.reservedTaxCents],
      [checkIf active "§860E carryover treatment"],
      [day v.noExpirationBefore]],
     List.replicate 3 [day x.priorYearEnd],
     [[traceIf active "No treaty exemption"]],
     List.replicate 3 [checkIf active "Anti-avoidance rules for intermediaries and group members"]]

def inversionLawCalcRule (k : String) (x : InvertedIssuer) : Option (Resolution InversionBill) := do
  guard (["US:7874"].contains k)
  let r ← reviewInversion x
  return .onlyWhen true r r

theorem inversionLawCalc_exact (k : String) (x : InvertedIssuer) (r : InversionBill) :
    resolve (inversionLawCalcRule k) x = some r ↔ permits (inversionLawCalcRule k) x r :=
  prescribed_effect _ _ _

inductive InversionLawQuestion where
  | inversionGainFloor (facts : InvertedIssuer)
  deriving Repr, ToJson, FromJson

def inversionLawPlan : InversionLawQuestion → Plan TradeEffect
  | .inversionGainFloor x => ⟨"US:7874",inversionGainFloorRows x⟩

abbrev inversionLawRule := readPlan inversionLawPlan
theorem inversionLaw_cases (k : String) (x : InversionLawQuestion) (v : Judgments TradeEffect) :
    resolve (inversionLawRule k) x = some v ↔ permits (inversionLawRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
