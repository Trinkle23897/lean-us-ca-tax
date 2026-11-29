import TaxLaw.RetirementRate
namespace TaxLaw.ReceiptsLaw
open Lean
-- §17081 applies Part II to individuals subject to contrary
-- provisions. This is a route selection question, not a ruling
-- that other California differences cannot exist.
inductive Incorporation where
 | otherRule | followSubjectToOverrides | former71by17091
 | changes17085 | removed17083 | removed17087 | noCurrentBody
 deriving DecidableEq,Repr,ToJson
structure Provision where
  n : Nat
  railroadPart72r : Bool
  otherControllingException : Bool
  deriving Repr,ToJson,FromJson
def enterPart (x : Provision) : Option Incorporation :=
 if x.n<71 || x.n>91 || (x.railroadPart72r && x.n != 72) then none
 else some (if x.otherControllingException then .otherRule
   else if x.n=71 then .former71by17091 else if x.n=85 then .removed17083
   else if x.n=86 || x.railroadPart72r then .removed17087 else if x.n=72 then .changes17085
   else if [76,81,89].contains x.n then .noCurrentBody else .followSubjectToOverrides)
def Specific (x : Provision) (v : Incorporation) : Prop :=
 (x.railroadPart72r → x.n=72) ∧ x.n≥71 ∧ x.n≤91 ∧
 (v = .otherRule ↔ x.otherControllingException) ∧
 (¬x.otherControllingException →
  (v = .former71by17091 ↔ x.n=71) ∧ (v = .removed17083 ↔ x.n=85) ∧
  (v = .removed17087 ↔ x.n=86 ∨ x.railroadPart72r) ∧
  (v = .changes17085 ↔ x.n=72 ∧ ¬x.railroadPart72r) ∧
  (v = .noCurrentBody ↔ x.n∈[76,81,89]))
theorem except_otherwise (x : Provision) (v : Incorporation) :
 enterPart x = some v ↔ Specific x v := by
 cases v <;> simp [enterPart,Specific] <;> grind
def portion (n : Nat) : Provision := ⟨n,false,false⟩

-- Former §215(c) authorizes regulations. Presence of a TIN
-- is a fact here. No tax identifier is collected.
structure Identification where
 transfer : Agreement
 prescribedByRegulation : Bool
 payeeSupplied : Bool
 payerIncludedOnPaidYearReturn : Bool
 deriving Repr,ToJson,FromJson
def requiredID (ca : Bool) (x : Identification) : Option (Bool × Bool) :=
 (regularPayment true ca x.transfer).map fun n =>
   let r := n>0 && x.prescribedByRegulation
   (r && !x.payeeSupplied,r && !x.payerIncludedOnPaidYearReturn)
theorem reporting_gaps (ca : Bool) (x : Identification) (v : Bool × Bool) :
 requiredID ca x = some v ↔ ∃ n, IncludibleMaintenance true ca x.transfer n ∧
  (v.1 = true ↔ x.prescribedByRegulation ∧ n>0 ∧ ¬x.payeeSupplied) ∧
  (v.2 = true ↔ x.prescribedByRegulation ∧ n>0 ∧ ¬x.payerIncludedOnPaidYearReturn) := by
 simp only [←payer_and_payee,requiredID]
 cases regularPayment true ca x.transfer <;> cases v <;> simp <;> grind

-- The additional-tax cross-reference by itself does not settle
-- California income timing or federal plan protection.
def calamity (f : RecoveryFacts) :=
 (disaster f).map DisasterTax.reliefFromAdditionalTax
theorem no_disaster_addition (f : RecoveryFacts) (n : Nat) :
 calamity f = some n ↔ ∃ v, Relief11 f v ∧ n=v.reliefFromAdditionalTax := by
 simp only [calamity,←allocated_once]
 cases disaster f <;> simp <;> grind

-- §§72(w),83(c)(4). Test each otherwise available employer
-- or employee portion and relevant residence at its own time.
-- The Secretary's rules may deem a portion not subject to
-- foreign tax. US/foreign tax status below is after that test.
structure ForeignBasis where
  nowUSCitizenOrResident : Bool
  compensationForPersonalServices : Bool
  nonresidentWhenWorked : Bool
  compensationForeignSource : Bool
  untaxedContributionEverywhere : Bool
  taxableIfCashThen : Bool
  nonresidentWhenEarningsPaidOrAccrued : Bool
  untaxedEarningsEverywhere : Bool
  contribution : Nat
  earnings : Nat
  deriving Repr,ToJson,FromJson
def removeBasis (x : ForeignBasis) : Nat × Nat :=
 let test := x.nowUSCitizenOrResident && x.compensationForPersonalServices
 (if test && x.nonresidentWhenWorked && x.compensationForeignSource &&
     x.untaxedContributionEverywhere && x.taxableIfCashThen then x.contribution else 0,
  if test && x.nonresidentWhenEarningsPaidOrAccrued && x.untaxedEarningsEverywhere then x.earnings else 0)
theorem different_times (x : ForeignBasis) (v : Nat × Nat) :
 some (removeBasis x) = some v ↔
  (if x.nowUSCitizenOrResident ∧ x.compensationForPersonalServices then
    (if x.nonresidentWhenWorked ∧ x.compensationForeignSource ∧ x.untaxedContributionEverywhere ∧
       x.taxableIfCashThen then v.1=x.contribution else v.1=0) ∧
    (if x.nonresidentWhenEarningsPaidOrAccrued ∧ x.untaxedEarningsEverywhere then v.2=x.earnings else v.2=0)
  else v=(0,0)) := by
  cases v;simp [removeBasis];grind
def expatriate : ForeignBasis := ⟨true,true,false,false,true,true,true,true,6400,840⟩

-- Prior RTC text specifies the affirmative S incorporation only.
def previousS (q : Listed.EntityRule) :=
 if q = .s then some Listed.Route.federalSubjectToOverrides else none
theorem no_specific_inference (q : Listed.EntityRule) (v : Listed.Route) :
 previousS q = some v ↔ q=.s ∧ v=.federalSubjectToOverrides := by
 simp [previousS];grind
end TaxLaw.ReceiptsLaw
