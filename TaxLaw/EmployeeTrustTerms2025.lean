import TaxLaw.PensionDisparityAndMatching
import TaxLaw.ClosedClassBenefits
import TaxLaw.ParticipationInStockBenefits
import TaxLaw.LongTermCareAndSoloAccruals

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
structure ArrangementOfTrust where
  scope : EmployeeFundTrust := {}
  maturity : Option PlanMaturity := none
  rights : Option RetentionOfBenefit := none
  closure : Option ClosureOfAccruals := none
  securities : Option EmployerSecuritiesElection := none
  payments : Option PlanPaymentRoute := none
  care : Option SupportDuringPlan := none
  selfSponsor : Option SelfSponsoredPlan := none
  elective : Option CashElectionsPlan := none
  matching : EmployerDeferral := {}
  integrated : Option IntegratedBenefits := none
  deriving Repr, ToJson, FromJson

def allEmployeeTrustRules (q : ArrangementOfTrust) : List Finding :=
  let x := q.scope
  let rmd := q.maturity.getD {}
  let mature := { rmd with definedBenefit := x.db, publicOrChurch := rmd.publicOrChurch || x.government }
  let m := q.matching
  let k := q.elective.getD {}
  let tests := q.elective.isSome && !x.db
  let cash := tests && k.includesCODA
  let closed := q.closure.getD {}
  List.flatten [
    trustIntroduction401 x,
    whenPlanApplies q.maturity.isSome (mandatoryPayoutRows mature),
    rightsInEmployeePlan x (q.rights.getD {}),
    whenPlanApplies q.closure.isSome (dailyCoverageRules x closed),
    whenPlanApplies (q.securities.isSome || q.payments.isSome)
      (electionsAndPayments401 x (q.securities.getD {}) (q.payments.getD {})),
    whenPlanApplies q.care.isSome (careAndOtherWithdrawals x (q.care.getD {})),
    whenPlanApplies q.selfSponsor.isSome (ownerAndOtherTerms401 (q.selfSponsor.getD {})),
    whenPlanApplies cash (electiveDeferralRules x k (substitutedADP m)),
    whenPlanApplies (cash && m.design == .simple) (simplePlanTerms401 m),
    whenPlanApplies (cash && (m.design == .basic || m.design == .qaca)) (automaticAndBasic401 m),
    whenPlanApplies cash (hardshipAndVestingRules k),
    whenPlanApplies (cash && m.design == .starter) (starterRules401 m),
    whenPlanApplies q.integrated.isSome (disparityRules401 x (q.integrated.getD {})),
    whenPlanApplies tests (matchingPercentRules m k.acp),
    closureProtectionRules closed]

def pensionAndSalaryElection (notice : Bool) : ArrangementOfTrust :=
  { scope := {compensation := 50000}, elective := some {
      coverage410 := true, hours := ⟨true,0,500,500,false⟩, adp := unequalWageADP 1002000,
      acp := unequalWageADP 1002000 }, matching := automaticNonelective notice }

def employerStockAndChild : ArrangementOfTrust :=
  { maturity := some inheritedPlanMinor,
    rights := some {
      esop := true, vested := 30000, portion409h := true,
      diedBeforeStart := true, fullPaymentToSpouseOrPermittedBeneficiary := true} }

def closingPensionAccruals : ArrangementOfTrust :=
  { scope := {
      db := true, compensation := 420000, payNewestFirst := [420000,390000,400000],
      employerYears := 25, annualEmployerDerivedFederalBenefit := 34000 },
    rights := some (judgmentAndSpouse true), closure := some (partialFreeze 150000) }

def salariedOwnerFund : ArrangementOfTrust :=
  { maturity := some (stillWorkingAt73 501), integrated := some (integratedProfitShare 140881) }

def coverageAtPlanYearEnd : ArrangementOfTrust :=
  { care := some (insuranceAtYearEnd true) }
end TaxLaw.CorporateEarningsLaw
