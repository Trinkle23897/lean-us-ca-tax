import TaxLaw.ExemptForeignPolicy

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Markets (Fraction)
inductive FinanceService where
  | loans | discounts | leases | guarantees | cards | ownSupport | affiliateSupport
  | banking | securities | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure ForeignFinance where
  service : FinanceService
  grossUnrelatedFinance : Fraction
  unitGrossLocalUnrelated : Fraction
  activeRegulatedBank : Bool
  activeRegisteredBroker : Bool
  eligibleBankingActivitiesSubstantial : Bool
  onQBU : Bool
  genuineForeignCustomer : Bool
  customerAtHome : Bool
  directlyOperatedAtHome : Bool
  relatedEmployerSameHomeEligible : Bool
  workThere : Bool
  armsLengthAndLocallyEarnedFee : Bool
  earningsTaxedAtHome : Bool
  substantialHomeOperations : Bool
  regularUnrelatedTransactions : Bool
  timingOrOtherAvoidance : Bool
  avoidanceHomeOrSpecialArrangement : Bool
  accommodationCustomer : Bool
  dealerEquivalentAmount : Bool
  classificationsCustomerLocationAndUnitAmountsVerified : Bool
  deriving Repr, ToJson, FromJson
def financeValid (x : ForeignFinance) :=
  x.classificationsCustomerLocationAndUnitAmountsVerified && x.grossUnrelatedFinance.valid &&
    x.unitGrossLocalUnrelated.valid
def financeAntiAbuseSatisfied (x : ForeignFinance) :=
  x.regularUnrelatedTransactions && !x.timingOrOtherAvoidance && !x.avoidanceHomeOrSpecialArrangement &&
    !x.accommodationCustomer
def activeFinancial (x : ForeignFinance) :=
  let f := x.grossUnrelatedFinance
  x.activeRegulatedBank || x.activeRegisteredBroker || 10*f.owned > 7*f.total
def qualifiedFinancial (x : ForeignFinance) :=
  financeValid x && financeAntiAbuseSatisfied x && activeFinancial x && x.eligibleBankingActivitiesSubstantial
def agentAtHome (x : ForeignFinance) :=
  x.relatedEmployerSameHomeEligible && x.workThere && x.armsLengthAndLocallyEarnedFee
def localFinanceMinimum (x : ForeignFinance) :=
  let u := x.unitGrossLocalUnrelated
  x.activeRegisteredBroker || x.activeRegulatedBank || 10*u.owned > 3*u.total
def excludedFinance (x : ForeignFinance) :=
  qualifiedFinancial x && x.service != .other && x.genuineForeignCustomer && localFinanceMinimum x &&
  (x.customerAtHome || x.substantialHomeOperations) && x.earningsTaxedAtHome &&
  (x.directlyOperatedAtHome || agentAtHome x) && !(x.activeRegisteredBroker && x.dealerEquivalentAmount)
def financingTests (x : ForeignFinance) (present : Bool) (gross : Nat) : List Finding :=
  let yes := fun p => instructionIf (present && p)
  let n := fun p => amountIf (present && p) gross
  let q := qualifiedFinancial x
  let e := excludedFinance x
  let service := fun k => n (x.service == k)
  let affiliate := agentAtHome x
  let u := x.onQBU
  let indirect := x.avoidanceHomeOrSpecialArrangement
  [n e,yes q "Eligible CFC.",yes q "Active and substantial conduct.",
   yes (activeFinancial x) "Predominant financial business.",
   yes x.eligibleBankingActivitiesSubstantial "Substantial activity.",
   yes (activeFinancial x) "One of three tests met.",
   ratioIf present x.grossUnrelatedFinance.owned x.grossUnrelatedFinance.total,
   yes x.activeRegulatedBank "U.S. license or prescribed bank.",yes x.activeRegisteredBroker "Qualified registered or prescribed broker.",
   n e,n e,n (e && x.service != .other),n (e && !u),n (e && u),
   yes e "Qualifying business transaction.",yes x.genuineForeignCustomer "Customer outside the U.S.",
   yes (x.directlyOperatedAtHome || affiliate) "Substantially all activities conducted directly at home.",
   yes x.earningsTaxedAtHome "Earned at home under local tax law.",
   ratioIf (present && !x.activeRegulatedBank && !x.activeRegisteredBroker) x.unitGrossLocalUnrelated.owned x.unitGrossLocalUnrelated.total,
   yes (e && !x.customerAtHome) "Cross-border customer supported by substantial home operations.",
   yes q "Test corporation and each QBU separately.",n (!u),n u,
   yes affiliate "Deem qualifying affiliate work performed directly.",
   yes x.relatedEmployerSameHomeEligible "Related eligible CFC in same country.",
   yes x.workThere "Employees perform work there.",yes x.armsLengthAndLocallyEarnedFee "Arm's length local compensation.",
   n (!(x.service matches .banking | .securities | .other)),
   service .loans,service .discounts,service .leases,service .guarantees,service .cards,
   n (x.service == .ownSupport || x.service == .affiliateSupport),service .ownSupport,service .affiliateSupport,
   yes (financeValid x) "Apply customer and home-country definitions.",
   yes x.genuineForeignCustomer "Acting as a customer.",
   yes (financeValid x) "Apply regulatory exceptions.",yes (!u) "Country of formation.",yes u "Principal-office country.",
   yes x.classificationsCustomerLocationAndUnitAmountsVerified "Apply prescribed location rules.",
   yes u "§989(a) unit.",yes affiliate "Apply §954(d)(3).",
   yes (x.dealerEquivalentAmount && x.activeRegisteredBroker) "Use the dealer exception instead.",
   yes (!financeAntiAbuseSatisfied x) "Apply anti-abuse rules to financing and dealer income.",
   yes x.timingOrOtherAvoidance "Exclude eligibility-driven timing or other items.",
   yes (!x.regularUnrelatedTransactions) "Disregard entity without regular unrelated transactions.",
   yes indirect "Disregard avoidance arrangements.",yes indirect "Check interposed home entities.",
   yes indirect "Check special purpose arrangements.",yes indirect "Principal purpose test.",
   yes x.accommodationCustomer "Disregard accommodation customer.",
   yes (financeValid x) "Apply prescribed home-country and business rules."]
def foreignLending (localPercent : Nat) : ForeignFinance :=
  ⟨.loans,⟨71,100⟩,⟨localPercent,100⟩,false,false,true,true,true,false,false,true,true,true,true,true,
    true,false,false,false,false,true⟩
theorem finance_is_local_and_company_wide :
    excludedFinance (foreignLending 31) ∧ !excludedFinance (foreignLending 30) ∧
    !excludedFinance {foreignLending 31 with grossUnrelatedFinance := ⟨70,100⟩} ∧
    !excludedFinance {foreignLending 31 with armsLengthAndLocallyEarnedFee := false} := by decide +kernel
end TaxLaw.CorporateEarningsLaw
