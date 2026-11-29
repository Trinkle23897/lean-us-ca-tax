import TaxLaw.ClosingRegistration
namespace TaxLaw.MembersLaw
open Lean
open StateOwner
open California (Date)
inductive Organization where
  | lp (persons generals limited : Nat)
  | llc (members : Nat) (exemptHOrX corporationInState : Bool)
  | llp (localRegisteredOrForeignLLP : Bool)
  deriving Repr,ToJson,FromJson

def organized (formedUnderEligibleLaw : Bool) : Organization → Option Form
  | .lp n g l => if formedUnderEligibleLaw && n>1 && g>0 && l>0 then some .lp else none
  | .llc n e c => if formedUnderEligibleLaw && n>0 && !e && !c then some .llc else none
  | .llp a => if formedUnderEligibleLaw && a then some .llp else none

inductive EndOfFiling where
  |noneYet | lpCancellation | llcCancellation | llpNotice | foreignLLPWithdrawal | llpDissolvedAndWoundUp
  deriving Repr,ToJson,FromJson,DecidableEq
def endsRegistration : Form → EndOfFiling → Bool
  | .lp,.lpCancellation | .llc,.llcCancellation | .llp,.llpNotice |
    .llp,.foreignLLPWithdrawal | .llp,.llpDissolvedAndWoundUp => true
  | _,_ => false

structure RecordState where
  formedAsSuchUnderApplicableLaw : Bool
  entity : Organization
  acceptanceOrRegistration : Bool
  qualifyingClosingEventBeforeThisYear : EndOfFiling
  designatedFinalReturn : Bool
  yearStart : Date
  nominalReturnDue : Date
  deriving Repr,ToJson,FromJson
structure Continuing where
  definedEntity : Bool
  registrationGroundThisYear : Bool
  ftbMustSendFinalFilingReminder : Bool
  annualNominalDateIfTaxed : Date
  estimateNominalDateIfFeeRequired : Option Date
  finalFeeNominalDateIfRequired : Option Date
  deriving DecidableEq,Repr,ToJson

def registrationAt (f : Form) (x : RecordState) : Option Continuing :=
  if !x.yearStart.valid || !x.nominalReturnDue.valid || x.yearStart.year != 2025 then none else
    let yes := organized x.formedAsSuchUnderApplicableLaw x.entity == some f
    some ⟨yes,yes && x.acceptanceOrRegistration && !endsRegistration f x.qualifyingClosingEventBeforeThisYear,
      yes && x.designatedFinalReturn,if f == .llc then Returns.fifteenth x.yearStart 3 else x.nominalReturnDue,
      if f == .llc then some (Returns.fifteenth x.yearStart 5) else none,
      if f == .llc then some x.nominalReturnDue else none⟩

theorem ongoing_and_due (f : Form) (x : RecordState) (v : Continuing) :
    registrationAt f x = some v ↔ x.yearStart.valid ∧ x.nominalReturnDue.valid ∧ x.yearStart.year=2025 ∧
    (v.definedEntity ↔ organized x.formedAsSuchUnderApplicableLaw x.entity=some f) ∧
    (v.registrationGroundThisYear ↔ v.definedEntity ∧ x.acceptanceOrRegistration ∧
       ¬endsRegistration f x.qualifyingClosingEventBeforeThisYear) ∧
    (v.ftbMustSendFinalFilingReminder ↔ v.definedEntity ∧ x.designatedFinalReturn) ∧
    (v.annualNominalDateIfTaxed,v.estimateNominalDateIfFeeRequired,v.finalFeeNominalDateIfRequired) =
      (if f=.llc then (Returns.fifteenth x.yearStart 3,some (Returns.fifteenth x.yearStart 5),some x.nominalReturnDue)
       else (x.nominalReturnDue,none,none)) := by
  rcases v with ⟨_,_,_,_,_,_⟩
  unfold registrationAt
  by_cases h : f=Form.llc <;> simp [h] <;> grind

def registered (f : Form) : RecordState :=
  let b : Organization := match f with
    | .lp => .lp 2 1 1 | .llc => .llc 2 false false | .llp => .llp true
  ⟨true,b,true,.noneYet,true,⟨2025,1,1⟩,⟨2026,3,15⟩⟩

def dutyTax (x : Nat × Nat × CallUp) :=
  2020 ≤ x.1 && x.1 < 2030 && deployed x.2.2 x.2.1
theorem call_out (x : Nat × Nat × CallUp) (v : Bool) :
    some (dutyTax x) = some v ↔ (v ↔ 2020 ≤ x.1 ∧ x.1 < 2030 ∧ x.2.1 ≤ 250000 ∧
      x.2.2.soleOwnerOnActiveUSServiceUnderExecutiveOrder ∧ ¬x.2.2.trainingProcessingOnlyOrPCS ∧
      (x.2.2.expenses > x.2.2.receipts ∨ x.2.2.ceases)) := by
  cases v <;> simp [dutyTax,deployed] <;> grind
def defineCease (x : Bool × Bool × Bool) :=
  (x.1 || x.2.1) && x.2.2
theorem define_operation (x : Bool × Bool × Bool) (v : Bool) :
    some (defineCease x) = some v ↔ (v ↔ (x.1 ∨ x.2.1) ∧ x.2.2) := by
  cases v <;> simp [defineCease] <;> grind
end TaxLaw.MembersLaw
