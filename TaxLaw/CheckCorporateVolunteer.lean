import TaxLaw.CheckCorporateChange
import TaxLaw.CheckCorporateRetailSitus

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

inductive RecognizedExemption where
  | state23701d | state23701f | federal501c3 | federal501c4 | none
  deriving DecidableEq, Repr, ToJson, FromJson

structure Volunteer where
  day : Date
  propertySold : Goods
  profitsSolelyForDepartmentPurposes : Bool
  membersOnRegularSalary : Nat
  organizedForVolunteerFireDepartmentPurposes : Bool
  protectsLivesPropertyAndEnvironmentInAreaFromFiresDisastersAndEmergencies : Bool
  throughEducationPreventionTrainingAndResponse : Bool
  status : RecognizedExemption
  officiallyRecognizedByLocalCountyCityOrDistrict : Bool
  supportedFullyOrPartlyByThatGovernment : Bool
  exclusivelyConnectedWithFirePreventionAndSuppressionInRecognizingArea : Bool
  forPublicToLessenGovernmentsProtectionBurden : Bool
  salesOfTangibleGoods2023Cents : Nat
  salesOfTangibleGoods2024Cents : Nat
  deriving Repr, ToJson, FromJson

def consumerAtFundraiser (q : Volunteer) :=
  q.membersOnRegularSalary == 0 && q.status != .none && q.organizedForVolunteerFireDepartmentPurposes &&
   q.protectsLivesPropertyAndEnvironmentInAreaFromFiresDisastersAndEmergencies &&
   q.throughEducationPreventionTrainingAndResponse && q.officiallyRecognizedByLocalCountyCityOrDistrict &&
   q.supportedFullyOrPartlyByThatGovernment && q.exclusivelyConnectedWithFirePreventionAndSuppressionInRecognizingArea &&
   q.forPublicToLessenGovernmentsProtectionBurden && q.profitsSolelyForDepartmentPurposes &&
   tpp q.propertySold && min q.salesOfTangibleGoods2023Cents q.salesOfTangibleGoods2024Cents < 10000000

def AllVolunteer (q : Volunteer) :=
  q.organizedForVolunteerFireDepartmentPurposes ∧ q.membersOnRegularSalary = 0 ∧
  q.protectsLivesPropertyAndEnvironmentInAreaFromFiresDisastersAndEmergencies ∧
  q.throughEducationPreventionTrainingAndResponse ∧
  q.status ∈ [RecognizedExemption.state23701d,.state23701f,.federal501c3,.federal501c4] ∧
  q.officiallyRecognizedByLocalCountyCityOrDistrict ∧ q.supportedFullyOrPartlyByThatGovernment ∧
  q.exclusivelyConnectedWithFirePreventionAndSuppressionInRecognizingArea ∧
  q.forPublicToLessenGovernmentsProtectionBurden

def DepartmentConsumer (q : Volunteer) :=
  Physical q.propertySold ∧ q.profitsSolelyForDepartmentPurposes ∧ AllVolunteer q ∧
    ¬(100000*100 ≤ q.salesOfTangibleGoods2023Cents ∧ 100000*100 ≤ q.salesOfTangibleGoods2024Cents)

theorem department_and_receipts (q : Volunteer) :
    consumerAtFundraiser q ↔ DepartmentConsumer q := by
  have e (s : RecognizedExemption) : s ≠ .none ↔
      s ∈ [RecognizedExemption.state23701d,.state23701f,.federal501c3,.federal501c4] := by
    cases s <;> simp
  simp [consumerAtFundraiser,DepartmentConsumer,AllVolunteer,←e,fixtures_and_lines]
  grind

structure FireStatus where
  treatedAsConsumerOfGoodsSold : Bool
  cdtfaAnnualRevenueLossEstimateToLegislatureUnder9795Before : Option Date
  statutorySunsetOnThatDay : Date
  deriving DecidableEq, Repr, ToJson

def fire2025 (q : Volunteer) : FireStatus :=
  if 20251001 ≤ q.day.stamp then ⟨consumerAtFundraiser q,some ⟨2026,1,1⟩,⟨2031,1,1⟩⟩
  else ⟨consumerAtFundraiser q,none,⟨2026,1,1⟩⟩

def DepartmentFindings (q : Volunteer) (v : FireStatus) :=
  (v.treatedAsConsumerOfGoodsSold ↔ DepartmentConsumer q) ∧
    ((q.day.stamp < 20251001 ∧ v.cdtfaAnnualRevenueLossEstimateToLegislatureUnder9795Before = none ∧
      v.statutorySunsetOnThatDay = ⟨2026,1,1⟩) ∨
     (20251001 ≤ q.day.stamp ∧
      v.cdtfaAnnualRevenueLossEstimateToLegislatureUnder9795Before = some ⟨2026,1,1⟩ ∧
      v.statutorySunsetOnThatDay = ⟨2031,1,1⟩))

def volunteer2020 := "CA:6018.10@RTC6018.10.2020781"
def volunteer2025 := "CA:6018.10@RTC6018.10.20252121"
def fundraiser (q : Volunteer) := underText (versionAt volunteer2020 volunteer2025 20251001 q.day)
   volunteer2025 q.day (fire2025 q)
def FundraisingLaw (q : Volunteer) :=
  VersionOf (SelectedText volunteer2020 volunteer2025 20251001 q.day) volunteer2025 q.day (DepartmentFindings q)

theorem sunsets_and_annual_report (q : Volunteer) (y : Outcome (Enactment FireStatus)) :
    fundraiser q = y ↔ FundraisingLaw q y := by
  apply edition (takes_effect _ _ _ _)
  intro r
  cases r
  simp [fire2025,DepartmentFindings,←department_and_receipts]
  grind

def departmentSale : Volunteer :=
  ⟨⟨2025,10,31⟩,volume,true,0,true,true,true,.state23701f,true,true,true,true,10000000,9999999⟩

def volunteerDepartment := rule FundraisingLaw fundraiser sunsets_and_annual_report departmentSale

theorem both_years_required :
    consumerAtFundraiser departmentSale ∧
    ¬consumerAtFundraiser {departmentSale with salesOfTangibleGoods2024Cents := 10000000} := by decide +kernel

end TaxLaw.CheckCorporate
