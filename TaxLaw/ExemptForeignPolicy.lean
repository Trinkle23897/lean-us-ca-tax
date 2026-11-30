import TaxLaw.BaseIncomeAfterExceptions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Markets (Fraction)
-- One home-country company or QBU and one contract. Fractions are
-- net written premiums after §953(e)(7) exclusions and joint allocations.
structure InsuranceHome where
  regulatedAndAuthorizedCFC : Bool
  subchapterL : Bool
  aggregateHomeUnrelated : Fraction
  companyOrUnitHomeUnrelated : Fraction
  branchPrincipalOfficeAndLicense : Option Bool
  earnedAtHome : Bool
  riskOutsideUS : Bool
  homeRisk : Bool
  substantialAtHome : Bool
  substantiallyAllNecessaryHere : Bool
  unrelatedInsuredGroup : Bool
  marketedToUSResidentForOutsideRisk : Bool
  unreportedMixedRisks : Bool
  relatedReinsurance : Bool
  swapsExemptAndOrdinaryPremiums : Bool
  regularIndependentBusiness : Bool
  reserveOrOtherPurposeRuleApplies : Bool
  lifeOrAnnuityUnderLocalRule : Bool
  noUSPersonCovered : Bool
  premiumsAndRiskLocationChecked : Bool
  deriving Repr, ToJson, FromJson
def validCarrierHome (x : InsuranceHome) :=
  x.premiumsAndRiskLocationChecked && x.aggregateHomeUnrelated.valid &&
  x.companyOrUnitHomeUnrelated.valid && (!x.homeRisk || x.riskOutsideUS)
def allowedInsuranceTests (x : InsuranceHome) :=
  x.regularIndependentBusiness && !x.reserveOrOtherPurposeRuleApplies &&
  !x.marketedToUSResidentForOutsideRisk && !x.unreportedMixedRisks
def premiumCountsHere (x : InsuranceHome) :=
  allowedInsuranceTests x && x.homeRisk && x.unrelatedInsuredGroup && !x.relatedReinsurance &&
  (x.branchPrincipalOfficeAndLicense.isNone || x.earnedAtHome)
def qualifiedForeignInsurer (x : InsuranceHome) :=
  validCarrierHome x && x.regulatedAndAuthorizedCFC && x.subchapterL && x.aggregateHomeUnrelated.majority
def contractExempt (x : InsuranceHome) :=
  let p := x.companyOrUnitHomeUnrelated
  qualifiedForeignInsurer x && x.branchPrincipalOfficeAndLicense.getD true &&
  10*p.owned > 3*p.total && allowedInsuranceTests x && x.riskOutsideUS &&
  (x.homeRisk || (x.substantialAtHome && x.substantiallyAllNecessaryHere))
def policyExempt (x : InsuranceHome) (relatedTest : Bool) :=
  contractExempt x && x.earnedAtHome && !x.swapsExemptAndOrdinaryPremiums && (!relatedTest || x.homeRisk)
def policyUnderHomeLaw (x : InsuranceHome) := x.lifeOrAnnuityUnderLocalRule && x.noUSPersonCovered
def homeCountryFindings (x : InsuranceHome) (net : Nat) : List Finding :=
  let yes := instructionIf
  let o := policyExempt x false
  let c := contractExempt x
  let q := qualifiedForeignInsurer x
  let branch := x.branchPrincipalOfficeAndLicense
  let home := x.companyOrUnitHomeUnrelated
  let company := x.aggregateHomeUnrelated
  let counts := premiumCountsHere x
  [yes q "Use the §953(e) active insurance tests.",
   amountIf o net,yes c "Exempt contract.",yes x.earnedAtHome "Taxed as home earnings.",
   amountIf x.swapsExemptAndOrdinaryPremiums 0,
   yes q "Determine earnings and policies separately.",
   amountIf (o && branch.isNone) net,amountIf (o && branch.isSome) net,
   yes x.riskOutsideUS "Outside property, liability, life or health.",
   ratioIf c home.owned home.total,yes counts "Home risk premiums eligible.",yes x.unrelatedInsuredGroup "Unrelated policy parties.",
   yes x.homeRisk "Home-country risk.",
   yes (c && !x.homeRisk) "Qualifying third-country risk.",
   yes x.substantialAtHome "Substantial home-country business.",yes x.substantiallyAllNecessaryHere "Substantially all policy work at home.",
   yes q "Qualifying insurer.",yes x.regulatedAndAuthorizedCFC "Authorized to serve unrelated customers.",
   ratioIf (validCarrierHome x) company.owned company.total,
   yes counts "Company or branch home risks.",yes counts "Home premiums with unrelated insured group.",
   yes (counts && branch.isSome) "Premium treated as earned by the branch at home.",
   yes x.subchapterL "Domestic counterpart would pay under subchapter L.",
   yes (branch == some true && q) "Qualifying QBU branch.",yes (branch.getD false) "Locally authorized branch.",
   yes q "Include the candidate branch in the company test.",
   yes (policyUnderHomeLaw x) "Disregard §§72(s), 101(f), 817(h) and 7702.",
   yes x.lifeOrAnnuityUnderLocalRule "Locally regulated life policy or annuity.",
   yes x.noUSPersonCovered "All specified contract parties are foreign.",
   yes (validCarrierHome x) "Use the applicable home jurisdiction.",
   yes branch.isNone "Country of organization.",yes branch.isSome "Principal office and authorization.",
   yes (allowedInsuranceTests x) "Apply special rules to underwriting and investment income.",
   yes x.reserveOrOtherPurposeRuleApplies "Apply §954(h)(7) with the insurance business rule.",
   yes (!x.regularIndependentBusiness) "Disregard items of an entity lacking regular unrelated transactions.",
   yes x.reserveOrOtherPurposeRuleApplies "Disregard avoidance-related reserve timing.",
   amountIf (x.marketedToUSResidentForOutsideRisk || x.unreportedMixedRisks) 0,
   yes x.marketedToUSResidentForOutsideRisk "Disqualifying U.S. marketing.",
   yes x.unreportedMixedRisks "Missing mixed-risk records or reports.",
   yes branch.isSome "Allocate shared contracts under prescribed rules.",amountIf x.relatedReinsurance 0,
   yes x.premiumsAndRiskLocationChecked "Locate risks under §953.",
   amountIf (policyExempt x true) net,yes x.premiumsAndRiskLocationChecked "Apply regulations to home-risk and activity facts.",
   yes q "Test investment income separately under §954(i)."]
def locallyInsured (home : Bool) : InsuranceHome :=
  ⟨true,true,⟨61,100⟩,⟨31,100⟩,some true,true,true,home,true,true,true,false,false,false,
    false,true,false,true,true,true⟩
theorem foreign_risk_and_premium_edges :
    policyExempt (locallyInsured false) false ∧ !policyExempt (locallyInsured false) true ∧
    policyExempt (locallyInsured true) true ∧
    !contractExempt {locallyInsured true with companyOrUnitHomeUnrelated := ⟨30,100⟩} ∧
    !contractExempt {locallyInsured true with aggregateHomeUnrelated := ⟨50,100⟩} ∧
    !premiumCountsHere {locallyInsured true with relatedReinsurance := true} := by decide +kernel
end TaxLaw.CorporateEarningsLaw
