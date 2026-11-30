import TaxLaw.ExpensesOnDeath

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
open Succession (Dedication)

inductive KindOfDevisee
  | publicBody | corporation | trustOrFund | lodge | veterans | esop
  deriving Repr, ToJson, FromJson, DecidableEq

structure CharitableDevisee where
  kind : KindOfDevisee
  qualifyingPurposeAndUseUnderRelevantParagraph : Bool
  disqualified508dOr4948 : Bool
  domesticOrPlaceRequirementMet : Bool
  satisfiesPoliticalPrivateBenefitAndFormTests : Bool
  qualifying664g : Bool
  daf : Bool
  nonIntegratedTypeIII : Bool
  acknowledgedExclusiveControl : Bool
  deriving Repr, ToJson, FromJson

namespace CharitableDevisee
def prohibitedSponsor (p : CharitableDevisee) (gift : Bool) :=
  p.kind== .lodge || p.kind== .veterans || (!gift && p.kind== .trustOrFund)
def fund (p : CharitableDevisee) (gift nonresident : Bool) :=
  !p.daf || (gift && nonresident) ||
    (!p.prohibitedSponsor gift && !p.nonIntegratedTypeIII && p.acknowledgedExclusiveControl)
def allowed (p : CharitableDevisee) (gift nonresident : Bool) :=
  let location := !(gift && nonresident && p.kind != .publicBody) || p.domesticOrPlaceRequirementMet
  let form := if p.kind== .esop then !gift && p.qualifying664g else
    p.qualifyingPurposeAndUseUnderRelevantParagraph && p.satisfiesPoliticalPrivateBenefitAndFormTests && location
  form && !p.disqualified508dOr4948 && p.fund gift nonresident
end CharitableDevisee

structure InterestRepair where
  before : Nat
  after : Nat
  otherwiseDeductible : Bool
  finalFormQualifies : Bool
  remainder : Bool
  equalPeriod : Bool
  termBefore : Nat
  termAfter : Nat
  effectiveFromTransfer : Bool
  fixedPaymentsBeforeVesting : Bool
  originalInstrumentBefore1979 : Bool
  estateReturnRequired : Bool
  lastReturnDateExtended : Date
  proceeding : Option Date
  whollyPassedByReturnDate : Bool
  trustFailsOnlyMinimum664d : Bool
  reducedTermOrPayoutToMeetMinimum : Bool
  voidByProceeding : Bool
  notified : Option Date
  deriving Repr, ToJson, FromJson

namespace InterestRepair
def deadline (x : InterestRepair) := California.Statute.plusDays 90 x.lastReturnDateExtended
def timely (x : InterestRepair) :=
  x.lastReturnDateExtended.valid && x.proceeding.any (fun p=>p.valid && p.stamp≤x.deadline.stamp)
def possible (x : InterestRepair) :=
  x.otherwiseDeductible && (x.fixedPaymentsBeforeVesting || x.originalInstrumentBefore1979 || x.timely)
def difference (x : InterestRepair) := max x.before x.after - min x.before x.after
def truncated (x : InterestRepair) := x.remainder && x.termBefore>20 && x.termAfter==20
def changed (x : InterestRepair) :=
  x.possible && x.finalFormQualifies && 20*x.difference≤x.before && (x.equalPeriod || x.truncated) && x.effectiveFromTransfer
def corrected (x : InterestRepair) := x.trustFailsOnlyMinimum664d && x.reducedTermOrPayoutToMeetMinimum && x.timely
def permitted (x : InterestRepair) := !x.voidByProceeding &&
  (x.changed || (x.possible && x.whollyPassedByReturnDate) || x.corrected)

def conditions (x : InterestRepair) (present : Bool) : List EstimateLine :=
  let t := fun b => metTest (present && b)
  let v := baseLine present
  let day := x.notified.map (fun d=>ISO.afterMonths d 12)
  [t x.permitted,t x.changed,v x.difference,v x.after,v x.before,t (x.difference*20≤x.before),
   t (x.equalPeriod || x.truncated),t (x.remainder && (x.equalPeriod || x.truncated)),t (!x.remainder && x.equalPeriod),
   t x.effectiveFromTransfer,t x.truncated,t x.possible,t x.otherwiseDeductible,t x.fixedPaymentsBeforeVesting,
   t x.timely,quarterDate (present && x.estateReturnRequired) x.deadline,quarterDate (present && !x.estateReturnRequired) x.deadline,
   t x.originalInstrumentBefore1979,t x.finalFormQualifies,baseLine (present && x.changed) (min x.before x.after),
   t (x.possible && x.whollyPassedByReturnDate),quarterDate (present && day.isSome) (day.getD x.deadline),
   t present,t present,numbers present 170,numbers present 642,t x.trustFailsOnlyMinimum664d,
   t (x.voidByProceeding && x.timely),t x.corrected,
   taxLine (present && x.voidByProceeding && x.timely) "Deny deductions and attribute prior transactions to transferor."]
end InterestRepair

def trustChanges (after : Nat) : InterestRepair :=
  ⟨80000,after,true,true,true,false,24,20,true,false,false,true,⟨2025,1,1⟩,some ⟨2025,4,1⟩,false,false,false,false,some ⟨2025,8,5⟩⟩

structure FractionalArtGift where
  allInterestsBeforeInDonor : Bool
  allInterestsBeforeInDonorAndDonee : Bool
  proportionalRegulation : Bool
  initial : Date
  death : Option Date
  asOf : Date
  allGivenToDoneeOrPermittedSuccessor : Option Date
  substantialPossessionDuringWindow : Bool
  relatedUseDuringWindow : Bool
  priorAllowed : Nat
  recaptureInterest : Nat
  deriving Repr, ToJson, FromJson

namespace FractionalArtGift
def initiallyAllowed (x : FractionalArtGift) :=
  x.allInterestsBeforeInDonor || x.allInterestsBeforeInDonorAndDonee || x.proportionalRegulation
def untilDate (x : FractionalArtGift) :=
  let tenth := ISO.afterMonths x.initial 120
  let death := x.death.getD tenth
  if death.stamp<tenth.stamp then death else tenth
def completed (x : FractionalArtGift) := x.allGivenToDoneeOrPermittedSuccessor.any (fun d=>d.stamp≤x.untilDate.stamp)
def recovery (x : FractionalArtGift) : Option Nat := do
  guard (x.initial.valid && x.asOf.valid && x.untilDate.valid && x.initial.stamp≤x.asOf.stamp &&
    x.death.all (fun d=>d.valid && x.initial.stamp≤d.stamp) &&
    x.allGivenToDoneeOrPermittedSuccessor.all (fun d=>d.valid && x.initial.stamp≤d.stamp && d.stamp≤x.asOf.stamp))
  guard (x.untilDate.stamp≤x.asOf.stamp)
  return if x.completed && x.substantialPossessionDuringWindow && x.relatedUseDuringWindow then 0 else x.priorAllowed
end FractionalArtGift

structure DedicationTerms where
  who : CharitableDevisee
  transferredAndIncluded : Nat
  value : Nat
  burden : Nat
  nonresidentAlienDonor : Bool := false
  dividedWithNoncharity : Bool := false
  exception170f3B : Bool := false
  qualifiedRemainder : Bool := false
  guaranteedOrAnnualUnitrustInterest : Bool := false
  qualifiedPerpetualRestriction : Bool := false
  tangibleCopyrightedArtSeparatedOnlyFromCopyright : Bool := false
  relatedUseByPublicOrOperating501c3 : Bool := false
  repair : Option InterestRepair := none
  fraction : Option FractionalArtGift := none
  unexercisedRightTerminatesBeforeDue : Bool := false
  appointment2041 : Bool := false
  crossReference : Option Nat := none
  deriving Repr, ToJson, FromJson

namespace DedicationTerms
def article (x : DedicationTerms) (gift : Bool) : Dedication :=
  let p := x.who
  let real := x.qualifiedPerpetualRestriction && !(gift && x.nonresidentAlienDonor)
  let art := x.tangibleCopyrightedArtSeparatedOnlyFromCopyright && x.relatedUseByPublicOrOperating501c3
  let plain := !x.dividedWithNoncharity || x.exception170f3B || x.qualifiedRemainder ||
    x.guaranteedOrAnnualUnitrustInterest || real || art
  let reformed := !(gift && x.nonresidentAlienDonor) && x.repair.any InterestRepair.permitted
  let value := if plain then x.value else min x.value ((x.repair.map fun r =>
    if r.possible && r.whollyPassedByReturnDate then r.before else min r.after r.before).getD 0)
  ⟨p.allowed gift x.nonresidentAlienDonor && (!gift || x.fraction.all FractionalArtGift.initiallyAllowed),
   (plain || reformed) && !x.repair.any (·.voidByProceeding), value, x.burden, x.transferredAndIncluded⟩
def deduction (x : DedicationTerms) (gift : Bool) := Succession.charitablePortion (x.article gift)
end DedicationTerms

def bequestReformed (amount : Nat) : DedicationTerms :=
  {who:=⟨.corporation,true,false,true,true,false,false,false,true⟩,transferredAndIncluded:=100000,value:=100000,
   burden:=0,dividedWithNoncharity:=true,repair:=some (trustChanges amount)}

theorem repair_within_five_percent :
    (bequestReformed 84000).deduction false=80000 ∧ (bequestReformed 84001).deduction false=0 ∧
    (bequestReformed 76000).deduction true=76000 ∧
    ({trustChanges 84000 with proceeding:=some ⟨2025,4,2⟩} : InterestRepair).changed=false := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
