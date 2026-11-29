import TaxLaw.AbroadPayments
namespace TaxLaw.Withheld
open SourceReading Lean

-- Chapter 3: only actual withholding is credited. Discharge of
-- unwithheld principal by the payee does not discharge other charges.
structure Agent where
  required : Nat
  actuallyHeld : Nat
  properlyRemitted : Nat
  grossReported : Nat
  returnTax : Nat
  taxSubsequentlyPaid : Bool
  otherwiseImposedPenaltyAndInterest : Nat
  deriving Repr, ToJson, FromJson
def trustPart (a : Agent) := min a.actuallyHeld a.required
def outstanding (a : Agent) :=
  (if a.taxSubsequentlyPaid then trustPart a else a.required)-a.properlyRemitted
def agentPays : Article "US:1461" :=
  ⟨direct (fun a : Agent => a.required > 0)
     (fun a => (a.required,min a.required a.properlyRemitted))⟩
def recipientCredit : Article "US:1462" :=
  ⟨direct (fun a : Agent => a.required > 0)
     (fun a => (a.grossReported,(a.returnTax:Int)-a.actuallyHeld))⟩
def noSecondCollection : Article "US:1463" :=
  ⟨direct (fun a : Agent => a.actuallyHeld < a.required && a.taxSubsequentlyPaid)
     (fun a => (outstanding a,a.otherwiseImposedPenaltyAndInterest))⟩
def refundAgent : Article "US:1464" :=
  ⟨direct (fun x : Nat × Bool => x.1 > 0) (fun x => (x.1,!x.2))⟩
theorem paid_not_held (x : Agent) (p : x.taxSubsequentlyPaid) (t : x.actuallyHeld = 0) :
    outstanding x = 0 := by simp [outstanding,p,t,trustPart]

-- Proper chapter 4 withholding. The second output indicates
-- whether the special prohibition of refund interest applies.
structure RefundTest where
  primaFacieExcess : Nat
  requiredOwnershipInformationGiven : Bool
  beneficialOwnerFFIProper1471Withholding : Bool
  treatyReductionCents : Option Nat
def ownerRefund (v : RefundTest) :=
  if !v.requiredOwnershipInformationGiven then 0
  else if v.beneficialOwnerFFIProper1471Withholding then
    min v.primaFacieExcess (v.treatyReductionCents.getD 0)
  else v.primaFacieExcess
def specialCredit : Article "US:1474" :=
  ⟨direct (fun _ => true) (fun x => (ownerRefund x,x.beneficialOwnerFFIProper1471Withholding))⟩
theorem missing_information (q : RefundTest) (h : q.requiredOwnershipInformationGiven = false) :
    ownerRefund q = 0 := by simp [ownerRefund,h]

structure Outbound where
  pay : Payment
  withholdableAsClassified : Bool
  chapterFourStatus : Financial
  bothChaptersSameBaseSingleBeneficialOwnerNoOtherRules : Bool
  deriving Repr, ToJson, FromJson
structure Statement where
  chapterThreeIfAloneCents : Nat
  chapterFourCents : Nat
  additionalChapterThreeCents : Nat
  totalCents : Nat
  netCashCents : Nat
  deriving DecidableEq, Repr, ToJson
def twoChapters (p : Outbound) : Statement :=
  let g := p.pay.amountSubjectDollars
  let x := chapterThree p.pay
  let y := fourth p.withholdableAsClassified p.chapterFourStatus g
  let total := y+(x-y)
  ⟨x,y,x-y,total,100*g-total⟩
theorem overlap_removed (p : Outbound) :
    let x := twoChapters p
    x.totalCents = max x.chapterFourCents x.chapterThreeIfAloneCents := by
  simp only [twoChapters]; omega
def atSource (x : Outbound) : Except String Statement := do
  if !x.bothChaptersSameBaseSingleBeneficialOwnerNoOtherRules ||
     x.pay.confirmedTreatyMaximumBP.any (fun b => b > 3000) ||
     (x.pay.payee == .nonresidentIndividual && x.chapterFourStatus != .notApplicable) ||
     (x.withholdableAsClassified && !x.pay.domesticSource) ||
     (x.pay.category == .eligibleVisaScholarship && x.pay.payee != .nonresidentIndividual) then
    throw "Verify source, reliable treaty and status documentation, special rates, FDAP and one identical payment under both regimes. Exclude intermediaries, gross proceeds, special foreign partnerships and reporting exceptions."
  return twoChapters x
def bankDividend (reliable : Bool) : Outbound :=
  ⟨⟨.foreignCompany,.otherEnumerated,true,12000,false,false,false,some 1500⟩,true,.ffi reliable,true⟩
def fellowship (visa : Bool) : Outbound :=
  ⟨⟨.nonresidentIndividual,if visa then .eligibleVisaScholarship else .otherEnumerated,
          true,8000,false,false,false,none⟩,false,.notApplicable,true⟩
end TaxLaw.Withheld
