import TaxLaw.IndexedExemptions
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual
open California (Date)
-- The legal date and SSN test are independent for each person.
-- Married filing other than jointly needs its own legal
-- determination of "married" under §7703. Here confirmed when MFS.
structure Senior where
  birthday : Date
  workSSNIssuedBeforeAndListed : Bool
  deriving Repr,ToJson,FromJson
structure Claim151 where
  filing : Filing
  first : Senior
  jointSpouse : Option Senior
  grossAfterAdjustments : Int
  excluded911or931or933 : Nat
  deriving Repr,ToJson,FromJson
def reached65 (s : Senior) :=
  s.birthday.stamp ≤ 19610101 && s.workSSNIssuedBeforeAndListed
def units65 (x : Claim151) : Nat :=
  if x.filing == .mfs then 0 else
   (if reached65 x.first then 1 else 0) + (if x.jointSpouse.any reached65 then 1 else 0)
def correctDates (x : Claim151) :=
  ((x.filing == .mfj) == x.jointSpouse.isSome) &&
    (x.first::x.jointSpouse.toList).all (fun s => s.birthday.valid && s.birthday.year ≤ 2025)
def extra65 (x : Claim151) :=
  if correctDates x then some ((units65 x:Int) * B.seniorPerPerson x.filing
    (x.grossAfterAdjustments+x.excluded911or931or933)) else none
theorem individual_phaseout (x : Claim151) (v : Int) :
  extra65 x = some v ↔ correctDates x ∧
  (let excess := x.grossAfterAdjustments+x.excluded911or931or933 - (if x.filing = .mfj then 150000 else 75000)
   v = (units65 x:Int) * max 0 (6000 - (6*max 0 excess + 50)/100)) := by
  have t : B.seniorThreshold x.filing = (if x.filing = .mfj then 150000 else 75000) := by
    cases x.filing <;> decide +kernel
  have r (n : Int) : roundDollar n 100 = (n+50)/100 := by unfold roundDollar;omega
  simp [extra65,B.seniorPerPerson,t,r];grind

-- IRC §151(d)(5)(A), (B) and (d)(4). For other provisions,
-- entitlement survives the zero amount.
def otherPurposes (entitled151c : Bool) : Nat × Nat × Bool := (0,5200,entitled151c)
theorem zero_is_independent (eligible : Bool) (r : Nat × Nat × Bool) :
 some (otherPurposes eligible) = some r ↔ r.1 = 0 ∧ r.2.1 = 5200 ∧ r.2.2 = eligible := by
  obtain ⟨a,b,c⟩ := r
  simp [otherPurposes,eq_comm]
deriving instance Repr,ToJson,FromJson for PersonalCredit.Reference
theorem referrals (x : PersonalCredit.Reference) (whereTo : String) :
  some (PersonalCredit.seeInstead x) = some whereTo ↔
    (x = .estateOrTrust ∧ whereTo = "§642(b)") ∨
    (x = .nonresidentAlien ∧ whereTo = "§873(b)(3)") ∨
    (x = .maritalStatus ∧ whereTo = "§7703") := by cases x <;> simp [PersonalCredit.seeInstead,eq_comm]
def january65 (day : Nat) : Claim151 :=
 ⟨.mfj,⟨⟨1961,1,1⟩,true⟩,some ⟨⟨1961,1,day⟩,true⟩,170000,0⟩
end TaxLaw.ParentLaw
