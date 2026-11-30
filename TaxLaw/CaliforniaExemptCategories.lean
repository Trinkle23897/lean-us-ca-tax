import TaxLaw.AdditionalEntityExemptions
import TaxLaw.DedicationOfAssets
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw

def categoryDueTo (ok : Bool) :=
  instructionIf ok "Meets this California category subject to §23701 determination and applicable exclusions." ++
  instructionIf (!ok) "This category is unavailable."

def agriculturalExemptRows (z : Cooperative) : List Finding :=
  let a := agriculturalStatus z
  [instructionIf (a == some true) "Eligible labor, agriculture or horticulture category." ++
   instructionIf (a == some false) "Ineligible purpose or excluded §24404/5 cooperative without IRS §501(c)(5) determination.",
   instructionIf ([LaborPurpose.cultivate,.crops,.aquatic,.livestock].contains z.purpose) "Express agricultural inclusion.",
   reviewIf a.isNone "Check the pre-1983 law." ++ dateIf a.isSome ⟨1983,1,1⟩]

def publicBenefitsRows (x : Philanthropy) : List Finding :=
  let r := charitableStatus x
  [categoryDueTo r.charityCategory ++
   instructionIf (r.lackOfDedicationSoleRevocationBarred && !dedicatedTo false x.assets) "Lack of dedication alone cannot revoke this prior determination.",
   instructionIf r.sportsWaiver "Apply both amateur exceptions.",
   instructionIf (r.sportsWaiver && x.providesEquipmentOrFacilities) "Facilities and equipment permitted.",
   instructionIf r.localMembershipAloneProtected "Local or regional membership alone permitted.",
   instructionIf (onlySports x) "Exclusively fosters amateur competition and primarily conducts it or develops athletes at national or international level."]

def welfareCategoryRows (p : Bool × Bool × TaxExempt.Prior) : List Finding :=
  [categoryDueTo (TaxExempt.satisfies true (.welfare p.1 p.2.1 p.2.2)),
   instructionIf (!p.2.1) "Irrevocable §501(c)(4) dedication required."]

def titleCompanyRows (many : Bool) (x : TitleHolder) : List Finding :=
  let r := titleRelief many x
  [categoryDueTo r.meetsCategory ++ instructionIf r.exemptUnderPart11 "Recognized Part 11 exemption.",
   instructionIf (x.vehicle == .partnershipLLC || x.vehicle == .disregardedLLC) "Include as corporation despite §23038.",
   instructionIf r.chapter10_6TaxAndFeesExempt "No LLC chapter 10.6 tax and fees." ++ amountIf r.chapter10_6TaxAndFeesExempt 0]

def fraternalCategoryRows (x : DomesticSociety) : List Finding :=
  [categoryDueTo (domesticMember x),
   instructionIf (x.createdOrOrganizedInUS || x.underUSStateOrTerritoryLaw) "Domestic under California definition."]

structure EmployeeBenefitTrust where
  trustFundedOnlyByEmployees : Bool
  created : California.Date
  benefitUseLockedUntilEmployeeLiabilitiesPaid : Bool
  eligibleClassificationAndBenefitNondiscrimination : Bool
  electiveDeductibleDesignationsComply : Bool
  deriving Repr, FromJson, ToJson

def fundedTrustCategory (x : EmployeeBenefitTrust) :=
  let terms := x.created.valid && x.trustFundedOnlyByEmployees &&
    x.benefitUseLockedUntilEmployeeLiabilitiesPaid && x.eligibleClassificationAndBenefitNondiscrimination &&
    x.electiveDeductibleDesignationsComply
  TaxExempt.satisfies true (.employeePension x.created.stamp terms)

def issuedPensionTrustRows (x : EmployeeBenefitTrust) : List Finding :=
  [categoryDueTo (fundedTrustCategory x),
   instructionIf true "Omit only §501(c)(18)'s last §4979 sentence. Keep analogous §401(k)(8) corrections."]

structure SupplementalTrust where
  trustTermsAndBenefitsMeet501c17AD : Bool
  stateExempt23701i : Bool
  providesSupplemental501c17Di : Bool
  deriving Repr, FromJson, ToJson

def supplementalCategoryRows (p : SupplementalTrust) : List Finding :=
  let protect := p.stateExempt23701i && p.providesSupplemental501c17Di
  [categoryDueTo (TaxExempt.satisfies true (.unemploymentTrust p.trustTermsAndBenefitsMeet501c17AD)),
   instructionIf protect "Payment of specified supplemental benefits alone cannot defeat state VEBA exemption.",
   instructionIf true "In §501(c)(17)(E) test exemption under §23701.",
   instructionIf true "Substitute §23701i for §501(c)(9)."]

def propertyAssistanceRows (p : Assistance) : List Finding :=
  let v := financialStatus p
  [categoryDueTo v.1 ++ instructionIf v.1 "Deemed exclusively §23701f with earnings exclusively charitable.",
   instructionIf (p.recipient != .other) "Listed California governmental beneficiary.",
   instructionIf (!dedicatedTo true p.assets) "Require irrevocable §23701f purpose dedication.",
   instructionIf (dedicatedTo true p.assets) "Continuity or statutory dedication route satisfied." ++
     instructionIf v.2 "May request further FTB review of earlier §23701f revocation."]

def tenantConversionRows (q : Bool × Bool) : List Finding :=
  [categoryDueTo (TaxExempt.satisfies true (.mobile q.1 q.2)),
   instructionIf (q.1 && q.2) "Post-purchase management, maintenance or care alone permitted."]

def grandfatheredFund (day : Nat) : EmployeeBenefitTrust :=
  ⟨true,⟨1959,6,day⟩,true,true,true⟩

theorem creation_day_limits_trust :
    fundedTrustCategory (grandfatheredFund 24) ∧ !fundedTrustCategory (grandfatheredFund 25) := by decide +kernel

theorem charged_until_recognized :
    (titleRelief true ⟨.partnershipLLC,true,false⟩).meetsCategory ∧
    !(titleRelief true ⟨.partnershipLLC,true,false⟩).chapter10_6TaxAndFeesExempt ∧
    (titleRelief true ⟨.partnershipLLC,true,true⟩).chapter10_6TaxAndFeesExempt := by decide +kernel
end TaxLaw.CorporateEarningsLaw
