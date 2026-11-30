import TaxLaw.ProjectCreditTerms

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive AssistanceProgram where
  | housing1937 | housing1949 | development1965 | nationalHousing | foodAndNutrition
  | otherFederal | assistedLocal | unassistedLocal
  deriving Repr, DecidableEq, ToJson, FromJson

structure BenefitRefund where
  received : Date
  asOf : Date
  program : AssistanceProgram
  individualRefundOrAdvance : Bool
  earnedIncomeRefundToIndividualOrSpouse : Bool
  amount : Nat
  retained : Nat
  deriving Repr, ToJson, FromJson

def validRefund (x : BenefitRefund) :=
  x.received.valid && x.asOf.valid && x.received.stamp ≤ x.asOf.stamp && x.retained ≤ x.amount
def protectedRefund (x : BenefitRefund) := validRefund x && x.program != .unassistedLocal &&
  (x.individualRefundOrAdvance || x.earnedIncomeRefundToIndividualOrSpouse)
def resourceExclusion (x : BenefitRefund) :=
  if protectedRefund x && creditPeriodContains x.received 1 x.asOf then x.retained else 0
def assistanceRows (x : BenefitRefund) : CreditRows :=
  [[money (protectedRefund x) x.amount,money (protectedRefund x) (resourceExclusion x),
    note (protectedRefund x) "Exclude the refund from income and its retained amount from resources for twelve months.",
    requireReview (!validRefund x) "Reconcile receipt, determination date, beneficiary and remaining funds."]]
def specifiedProgram (q : AssistanceProgram) :=
  q != .otherFederal && q != .assistedLocal && q != .unassistedLocal
def earnedRefundRows (x : Option BenefitRefund) : CreditRows :=
  let applies := x.any (fun s => protectedRefund s && s.earnedIncomeRefundToIndividualOrSpouse &&
      specifiedProgram s.program)
  let exclude := fun (v : AssistanceProgram) =>
    [money (applies && x.any (fun s => s.program == v)) ((x.map BenefitRefund.amount).getD 0)]
  [[note applies "Special housing and nutrition program exclusion."],
   exclude .housing1937,exclude .housing1949,exclude .development1965,exclude .nationalHousing,exclude .foodAndNutrition,
   [money applies ((x.map resourceExclusion).getD 0),
    note applies "The receipt month and next month are protected. Section 6409 supplies the broader resource rule."]]

def refundReview (day : Nat) : BenefitRefund :=
  ⟨⟨2025,5,2⟩,⟨2026,5,day⟩,.foodAndNutrition,true,true,3409,800⟩
theorem resource_anniversary :
    resourceExclusion (refundReview 1) = 800 ∧ resourceExclusion (refundReview 2) = 0 ∧
    protectedRefund (refundReview 2) = true := by decide +kernel

end TaxLaw.BusinessCreditsLaw
