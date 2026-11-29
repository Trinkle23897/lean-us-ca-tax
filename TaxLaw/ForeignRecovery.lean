import TaxLaw.TransitAndTransfer
namespace TaxLaw.ReceiptsLaw
open Lean
open Listed
deriving instance Repr,ToJson,FromJson for Restored,ForeignBranch
def gross78 (after : Bool) (x : Deemed) : Option Nat :=
 if x.year ≠ (if after then 2026 else 2025) then none
 else some (if x.domesticElectingForeignCredit && !x.section245or245A then grossUp x else 0)
theorem full_not_discounted (after : Bool) (x : Deemed) (v : Nat) :
 gross78 after x = some v ↔ x.year = (if after then 2026 else 2025) ∧
 (if x.domesticElectingForeignCredit ∧ ¬x.section245or245A then
    v=x.a+x.dBeforeLimit+(if after then 0 else x.b) else v=0) := by
  cases after <;> simp [gross78,grossUp,beforeChange,afterChange] <;> grind
def taxesPaid (y : Nat) : Deemed := ⟨y,true,false,620,300,720⟩

-- §80(a) loss is on a §165(g)(2) security made worthless by
-- foreign governmental taking. Return ordinary and long-term
-- capital amounts, in that order, in the restoration year.
def restored80 (x : Restored) :=
 if x.domestic11or801ForeignTaking165g && !x.special1351 then
    let (n,c) := recovery x
    if c then (0,n) else (n,0)
 else (0,0)
theorem restore_character (x : Restored) (v : Nat × Nat) :
 some (restored80 x) = some v ↔
 (if x.capital then v.1=0 else v.2=0) ∧
 (let raw := min (x.allowedLoss-x.restoredPreviously) x.restoredNow
  if x.domestic11or801ForeignTaking165g ∧ ¬x.special1351 ∧ raw > x.noBenefitStillAvailable
  then v.1+v.2+x.noBenefitStillAvailable=raw else v.1+v.2=0) := by
 cases v;simp [restored80,recovery];grind
-- §91(a) branch status is under old §367(a)(3)(C). No duplicate
-- counts of income after the loss year through the transfer year.
-- Output US-source inclusion and duty to adjust both bases, per guidance.
def assets91 (x : ForeignBranch) :=
 let n := if x.domesticTransferredSubstantiallyAll && x.specified10PercentAndUSShareholderAfter
   then Listed.recapture x else 0
 (n,n != 0)
theorem transfer_basis (x : ForeignBranch) (v : Nat × Bool) :
 some (assets91 x) = some v ↔
 (v.2 = true ↔ v.1 > 0) ∧
 (let offset := x.eligibleLaterIncomeThroughTransferYear + x.recognized904f3 + x.otherTransferGain
  if x.domesticTransferredSubstantiallyAll ∧ x.specified10PercentAndUSShareholderAfter ∧
    offset < x.allowedPost2017PreTransferLosses then v.1+offset=x.allowedPost2017PreTransferLosses else v.1=0) := by
 cases v;simp [assets91,Listed.recapture];grind
def securities (elected : Bool) : Restored := ⟨true,elected,51000,true,30000,35000,6000⟩
def branch (also : Nat) : ForeignBranch := ⟨true,true,90000,50000,29000,also⟩

-- Subchapter L exception concerns characterization, not this
-- computation. FMV substitution is the Secretary's anti-avoidance
-- determination. Exempt plans/assets are established before this test.
def onContract (x : Policy) :=
 let notAnnuityOutsideL := x.legalEntityNotAgentForNaturalPerson && !protectedPolicy x
 (notAnnuityOutsideL,if notAnnuityOutsideL then buildUp x else 0)
theorem annual_growth (x : Policy) (v : Bool × Nat) :
 some (onContract x) = some v ↔
 (v.1 = true ↔ x.legalEntityNotAgentForNaturalPerson ∧ ¬x.estateByDeath ∧
  ¬x.exceptedPlanFundingAssetOrTermination ∧ ¬(x.singlePremium ∧ x.beginsWithinYear ∧ x.equalAtLeastAnnual)) ∧
 v.2 = (if v.1 then
    (x.substitutedFairValue.getD x.surrenderAtEnd + x.distributionsAllYears) -
      x.previousInclusions - x.premiumsNetOfDividends else 0) := by
 cases v;simp [onContract,buildUp,protectedPolicy];grind
def policy (immediate : Bool) : Policy := ⟨true,false,false,true,immediate,true,10800,none,500,10000,600⟩
end TaxLaw.ReceiptsLaw
