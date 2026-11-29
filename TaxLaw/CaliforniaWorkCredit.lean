import TaxLaw.FederalWorkCredit
import TaxLaw.StateYouth
namespace TaxLaw.ParentLaw
open Lean
open FilingCredit
open California (EarnedClaim Refundables)
-- Eligible residence and identification (SSN or eligible ITIN) are
-- tested against the California claim. Birthdays use the 3514 age
-- definition. The listed dollar tests and table lookup are derived.
structure WorkCA where
  statusIDsAndOtherRequirements : Bool
  daysResidence : Nat
  eligibleSpouseAge : Option Nat
  primaryAge : Nat
  youngChild : Bool
  counted : Nat
  earned : Int
  employeeCompensation : Nat
  netLossBeforeLimits : Nat
  investmentIncome : Nat
  agi : Int
  caRatio : Nat
  primaryPlacement : Option PlacementProof
  spousePlacement : Option PlacementProof
  deriving Repr,ToJson,FromJson
def knownCA (x : WorkCA) := x.caRatio ≤ 10000 && x.daysResidence ≤ 365 &&
  (!x.youngChild || 0 < x.counted) && (x.spousePlacement.isNone || x.eligibleSpouseAge.isSome)
def allowedCA (x : WorkCA) :=
  x.statusIDsAndOtherRequirements && 183 ≤ x.daysResidence && x.investmentIncome ≤ 4814 &&
  x.agi ≤ 32900 && (x.counted > 0 || x.primaryAge ≥ 18 || x.eligibleSpouseAge.any (· ≥ 18))
def claimCA (x : WorkCA) : EarnedClaim :=
  ⟨x.earned,x.investmentIncome,x.daysResidence,x.counted,x.youngChild,
    x.primaryPlacement.any (PersonalCredit.historyOK ∘ placement),
    x.spousePlacement.any (PersonalCredit.historyOK ∘ placement),
    x.employeeCompensation,x.netLossBeforeLimits⟩
def households (x : WorkCA) : TaxCode.Individual.Household :=
   {filing:=if x.eligibleSpouseAge.isSome then .mfj else .single,
    head:={age:=x.primaryAge}, spouse:=x.eligibleSpouseAge.map (fun a => {age:=a})}
def enteredCA (x : WorkCA) : Refundables :=
  if x.statusIDsAndOtherRequirements then California.refundables (households x) x.agi (claimCA x) x.caRatio
  else {}
def tableCA (x : WorkCA) : Int :=
  if x.earned = x.agi ∨ x.agi < (peak25 x.counted:Int) then compressed x.counted x.earned
  else min (compressed x.counted x.earned) (compressed x.counted x.agi)
def fosterCount (x : WorkCA) :=
   California.fosterUnit (claimCA x).eligibleHeadFosterHistory x.primaryAge +
    California.fosterUnit (claimCA x).eligibleSpouseFosterHistory (x.eligibleSpouseAge.getD 0)
def annualCA (x : WorkCA) : Refundables :=
   let t := tableCA x
   let youth := x.youngChild && x.counted > 0 && (t > 0 || zeroEarnings (claimCA x))
   let prorate := fun (n : Int) => California.portion n x.caRatio
   ⟨prorate t,if youth then prorate (California.youthCredit x.earned 1) else 0,
    if t > 0 then prorate (California.youthCredit x.earned (fosterCount x)) else 0⟩
theorem per_table (x : WorkCA) : tableCA x = California.calEITC x.earned x.agi x.counted := by
  simp only [tableCA,ftb_amounts,state_worksheet]
theorem state_three_credits (x : WorkCA) :
    enteredCA x = if allowedCA x then annualCA x else {} := by
  have a : ((households x).spouse.map TaxCode.Individual.Person.age).getD 0 =
           x.eligibleSpouseAge.getD 0 := by
     cases e : x.eligibleSpouseAge <;> simp [households,e]
  have k : (x.eligibleSpouseAge.any (· ≥ 18)) = true ↔ x.eligibleSpouseAge.getD 0 ≥ 18 := by
     cases x.eligibleSpouseAge <;> simp
  simp only [enteredCA,California.refundables,a,annualCA,per_table,allowedCA,
              zeroEarnings,fosterCount,claimCA,show (households x).head.age = x.primaryAge from rfl]
  grind

inductive Column where | earned | young | foster
def column : Column → Refundables → Int
  | .earned => Refundables.eitc
  | .young => Refundables.young
  | .foster => Refundables.foster
def readState (u : Column) (x : WorkCA) :=
   if knownCA x then some (column u (enteredCA x)) else none
theorem refundable_column (u : Column) (x : WorkCA) (z : Int) :
    readState u x = some z ↔ knownCA x ∧
      ((¬allowedCA x ∧ z = 0) ∨ (allowedCA x ∧ z = column u (annualCA x))) := by
   have h : column u {} = 0 := by cases u <;> rfl
   simp only [readState,state_three_credits]
   grind
def stateFor (c : Calendar) (b : Bool) (earned agi : Nat) : WorkCA :=
   let p := assignedRoles c b
   ⟨true,365,none,35,p.youngInState,p.countsInStateTable.toNat,earned,earned,0,
      (adult c b).taxableDepositInterest,agi,10000,none,none⟩
theorem eligible_count (c : Calendar) (b : Bool) (e t : Nat) : knownCA (stateFor c b e t) := by
   simp only [stateFor,knownCA,assignedRoles,expectedRoles]
   by_cases h : residentChild c b <;> simp [h]
end TaxLaw.ParentLaw
