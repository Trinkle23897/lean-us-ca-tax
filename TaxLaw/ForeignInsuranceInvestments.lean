import TaxLaw.ExemptForeignPolicy

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
structure ProtectedAssets where
  policy : InsuranceHome
  lifeOrAnnuity : Bool
  netSurrender : Nat
  regulatoryReserve : Nat
  foreignStatement : Nat
  equalizationAndExcludedReserves : Nat
  approvedStatementMethod : Bool
  unearnedExemptPremiums : Nat
  earnedExemptPremiums : Nat
  investments : Nat
  unrelatedReturn : Bool
  separateAccount : Bool
  allocationsRatesPatternsAndTablesChecked : Bool
  deriving Repr, ToJson, FromJson
def statement954 (a : ProtectedAssets) := a.foreignStatement-a.equalizationAndExcludedReserves
def reserve954 (a : ProtectedAssets) :=
  let cap := statement954 a
  min cap (if !a.lifeOrAnnuity then a.regulatoryReserve
           else if a.approvedStatementMethod then cap
           else max a.netSurrender a.regulatoryReserve)
def allowedAssetsTimes30 (a : ProtectedAssets) :=
  -- Keep the one-third and ten-percent components exact before comparison.
  let r := reserve954 a
  30*r + 24*a.unearnedExemptPremiums + if a.lifeOrAnnuity then 3*r else 10*a.earnedExemptPremiums
def investmentsValid (a : ProtectedAssets) :=
  validCarrierHome a.policy && a.allocationsRatesPatternsAndTablesChecked &&
    a.equalizationAndExcludedReserves ≤ a.foreignStatement
def investmentsExempt (a : ProtectedAssets) :=
  investmentsValid a && contractExempt a.policy && a.unrelatedReturn && a.investments > 0 &&
    30*a.investments ≤ allowedAssetsTimes30 a
def exemptInvestmentRows (a : ProtectedAssets) (use : Bool) (income : Nat) : List Finding :=
  let ok := use && investmentsValid a
  let exempt := ok && investmentsExempt a
  let life := ok && a.lifeOrAnnuity
  let other := ok && !a.lifeOrAnnuity
  let r := reserve954 a
  let yes := instructionIf
  [amountIf exempt income,amountIf exempt a.investments,
   shareIf ok (5*r+4*a.unearnedExemptPremiums) 5,
   shareIf ok (allowedAssetsTimes30 a) 30,shareIf other a.earnedExemptPremiums 3,shareIf life r 10,
   yes ok "Attribute investment income by contract.",
   amountIf (ok && a.separateAccount) income,amountIf (ok && !a.separateAccount) income,
   amountIf ok r,amountIf other a.unearnedExemptPremiums,
   yes other "Use the functional currency midterm rate.",yes other "Apply the foreign loss payment pattern.",
   amountIf (life && !a.approvedStatementMethod) (max a.netSurrender a.regulatoryReserve),
   amountIf life a.netSurrender,amountIf life a.regulatoryReserve,
   amountIf (life && a.approvedStatementMethod) (statement954 a),
   amountIf ok (statement954 a),amountIf life a.regulatoryReserve,
   yes life "Use the applicable functional currency interest rate.",
   yes life "Apply the highest permitted foreign statement assumption.",
   yes life "Use appropriate local mortality and morbidity tables.",
   yes (life && a.policy.branchPrincipalOfficeAndLicense.isSome) "Approved company assumptions may apply to the branch.",
   yes ok "Apply §953(e) terms."]
def investedReserves (n : Nat) : ProtectedAssets :=
  ⟨locallyInsured true,true,41000,39000,40000,2000,false,0,0,n,true,true,true⟩
theorem actual_reserve_limits_investments :
    reserve954 (investedReserves 41800) = 38000 ∧
    investmentsExempt (investedReserves 41800) ∧ !investmentsExempt (investedReserves 41801) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
