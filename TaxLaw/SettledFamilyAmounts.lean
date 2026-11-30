import TaxLaw.RecoveryAndUtilityCapital
import TaxLaw.GiftsAndDisability

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ProtectedLaw

def assignmentRows130 (x : HealthPay.Assignment) : List EstimateLine :=
  let ok := HealthPay.agreed x
  let a := (HealthPay.reduced x)
  let assets := fun (f : HealthPay.Asset → Bool) => numbers true (x.funding.filter f).length
  let rights := taxLine x.fixedUnchangeablePeriodicNoIncreasedObligation "Fixed terms and liability."
  [baseLine ok a.excluded,assets (HealthPay.funded x.date),
   baseLine ok a.remainingBases.sum,taxLine (ok && a.gainsOrdinary) "Ordinary gain.",
   taxLine ok "Qualified assignment.",taxLine x.fromPartyForPhysicalDamagesOrWorkersComp "Party liable for injury or sickness.",
   taxLine ok "Payment requirements met.",rights,rights,rights,taxLine x.exempt104a1Or2 "Exempt under §104(a).",
   taxLine (ok && a.ignoreEnhancedCreditorRightsForTiming) "Disregard enhanced creditor rights.",
   assets (HealthPay.funded x.date),assets (·.designatedToFund),assets (·.reasonablyRelatedDatesAndNoExcessPayment),
   assets (·.designatedToFund),assets (fun t => x.date.valid && t.purchased.valid &&
     civilDay t.purchased ≤ civilDay x.date+60 &&
     civilDay x.date ≤ civilDay t.purchased+60)]

def counted131 (xs : List (FosterCase × Nat)) (difficulty young : Bool) :=
  let allowed := xs.filter fun (f,_) =>
    (fosterRule f).any (fun e => e.1 == difficulty) && (decide (f.age < 19) == young)
  let bound := if young then (if difficulty then 10 else allowed.length) else 5
  ((allowed.take bound).map Prod.snd).sum

def fosterRows131 (xs : List (FosterCase × Nat)) : List EstimateLine :=
  let n := fun (f : FosterCase → Bool) => numbers true (xs.filter (fun (x,_) => f x)).length
  let valid := n (fun x => (fosterRule x).isSome)
  let official := fun b => accepted b && b != .publicAgency
  let agencies := fun k => n (fun x => x.placedBy== .authorized k true || x.paidBy== .authorized k true)
  let young := counted131 xs true true
  let adult := counted131 xs true false
  let care := counted131 xs false true + counted131 xs false false
  let extra := baseLine true (young+adult)
  [baseLine true (care+young+adult),valid,valid,n (fun x => accepted x.paidBy),
   n (fun x => x.paidBy== .publicAgency),n (fun x => official x.paidBy),
   valid,baseLine true care,extra,n (fun x => x.placedResidesAndCaredForInHomeOfProvider && accepted x.placedBy),
   n (fun x => x.placedBy== .publicAgency),n (fun x => official x.placedBy),
   n (fun x => official x.placedBy || official x.paidBy),agencies .stateOrSubdivision, agencies .designatedEntity,
   n (·.stateOrMunicipalFosterProgram),baseLine true (counted131 xs false false),
   extra,extra,n (·.stateDeterminedNeedForExtraPayment),n (·.additionalCareForPhysicalMentalOrEmotionalCondition),
   n (·.placedResidesAndCaredForInHomeOfProvider),n (·.payerDesignatedItAsAdditionalCare),extra,baseLine true young,baseLine true adult]

def elevenCareCases := List.replicate 11 (placementAt 18,1000) ++ List.replicate 6 (placementAt 19,500)

theorem two_difficulty_groups :
    counted131 elevenCareCases true true + counted131 elevenCareCases true false=12500 := by decide

end TaxLaw.IncomeDeductionsLaw
