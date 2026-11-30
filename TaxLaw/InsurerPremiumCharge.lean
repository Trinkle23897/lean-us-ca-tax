import TaxLaw.MarketEntries
import TaxLaw.DirectPolicy

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def premiumStage (x : Insurers.PaidPolicy) (b : Bool) :=
  clause (b && Insurers.foreignInstrument x) (Insurers.exceptions4371 x)
    (TradeEffect.ratio (Insurers.foreignExcise x) 100)

def insurancePaperRows (x : Insurers.PaidPolicy) : TradeRows :=

  [[premiumStage x true],
   [premiumStage x (x.kind == .casualty || x.kind == .indemnityBond)],
   [premiumStage x (x.kind == .lifeSicknessAccidentOrAnnuity)],
   [premiumStage x (x.kind == .reinsurance)]]

def foreignPolicyRoleRows (x : Insurers.PaidPolicy) : TradeRows :=

  [[traceIf (Insurers.foreignInstrument x) "Foreign issuer"],
   [premiumStage x (x.kind == .casualty)],
   [premiumStage x (x.kind == .indemnityBond)],
   [traceIf (Insurers.coveredRisk x) "Covered risk"],
   [traceIf x.domesticInsuredAndAtLeastPartlyUSRisk "Domestic insured"],
   [traceIf x.foreignInsuredUSBusinessAndUSRisk "Foreign insured with domestic operations"],
   [premiumStage x (x.kind == .lifeSicknessAccidentOrAnnuity)],
   [premiumStage x (x.kind == .reinsurance)]]

def ignoredInsuranceRows (x : Insurers.PaidPolicy) : TradeRows :=

  [[valueIf (Insurers.section4373Exception x) 0],
   [valueIf (x.effectivelyConnected && !x.exemptFrom882aByTreaty) 0],
   [valueIf (x.kind == .indemnityBond && x.qualifiesForRequiredFederalBondException) 0]]

abbrev InsurerQuarter := Insurers.DirectCase
abbrev DomesticPremiumExcise := Insurers.Excise
def foreignInsuredDue (x : InsurerQuarter) := (Insurers.nonadmitted x).toOption

def federalPolicy : Insurers.PaidPolicy :=
  ⟨.casualty,1901,true,false,true,false,false,false,false,false,false,false,false,false⟩
theorem partial_premium_dollar_and_effective_connection :
    Insurers.foreignExcise federalPolicy = 80 ∧
    Insurers.foreignExcise {federalPolicy with effectivelyConnected := true} = 0 ∧
    Insurers.foreignExcise {federalPolicy with effectivelyConnected := true,exemptFrom882aByTreaty := true} = 80 :=
  by decide +kernel

def policyDutyCalcRule (k : String) (x : InsurerQuarter) : Option (Resolution DomesticPremiumExcise) := do
  guard (["US:4371","US:4372","US:4373"].contains k)
  let r ← foreignInsuredDue x
  return .onlyWhen true r r

theorem policyDutyCalc_exact (k : String) (x : InsurerQuarter) (r : DomesticPremiumExcise) :
    resolve (policyDutyCalcRule k) x = some r ↔ permits (policyDutyCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PolicyDutyIssue where
  | insurancePaper (facts : Insurers.PaidPolicy)
  | foreignPolicyRole (facts : Insurers.PaidPolicy)
  | ignoredInsurance (facts : Insurers.PaidPolicy)
  deriving Repr, ToJson, FromJson

def policyDutyPlan : PolicyDutyIssue → Plan TradeEffect
  | .insurancePaper x => ⟨"US:4371",insurancePaperRows x⟩
  | .foreignPolicyRole x => ⟨"US:4372",foreignPolicyRoleRows x⟩
  | .ignoredInsurance x => ⟨"US:4373",ignoredInsuranceRows x⟩

abbrev policyDutyRule := readPlan policyDutyPlan
theorem policyDuty_cases (k : String) (x : PolicyDutyIssue) (v : Judgments TradeEffect) :
    resolve (policyDutyRule k) x = some v ↔ permits (policyDutyRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
