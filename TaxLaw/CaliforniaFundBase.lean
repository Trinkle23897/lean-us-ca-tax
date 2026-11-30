import TaxLaw.CompanyBusinessTests
import TaxLaw.DiversificationAndFundRelief
import TaxLaw.TrustStatusConformity
import TaxLaw.TaxableMortgageInterests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw

/-- Core income already includes the state-taxable interest. Ordinary paid and
    gain dividends exclude the exempt-interest dividend recorded here. -/
structure RegulatedCompanyBase where
  base : Funds.Return
  exemption17145AndReportingVerified : Bool
  interestExemptIfIndividual : Nat
  disallowed24360bOr24425 : Nat
  exemptDividendPaid : Nat
  includedInStateGross : Nat
  deriving Repr, ToJson, FromJson

def netExemptInterest (p : RegulatedCompanyBase) :=
  p.interestExemptIfIndividual - p.disallowed24360bOr24425
def dividendInterestPaid (q : RegulatedCompanyBase) :=
  min q.exemptDividendPaid q.includedInStateGross
def ricInterestBill (p : RegulatedCompanyBase) : Option Funds.Bill := do
  guard (p.exemptDividendPaid == 0 || (p.exemption17145AndReportingVerified &&
    p.exemptDividendPaid ≤ netExemptInterest p))
  ricBill true {p.base with ordinaryPaid2025 := p.base.ordinaryPaid2025 + dividendInterestPaid p}

def stateFundIncome (q : RegulatedCompanyBase) : List Finding :=
  let b := ricInterestBill q
  let x := q.base
  let ok := b.isSome
  let relief := ok && Funds.assetTax true x.tests > 0
  [instructionIf ok "Omit the §852(b)(1) tax." ++ reviewIf (!ok) "Verify RIC status, state distributions and interest attribution.",
   optionalAmount (b.map (·.regularTaxIncludingMinimum)) ++ optionalAmount (b.map (·.total)),
   amountIf relief 12500,
   ratioIf relief 884 10000 ++ amountIf ok (Funds.assetTax true x.tests),
   instructionIf relief "Tax subject to state deficiency procedures.",
   amountIf ok (Funds.incomeLevy true x.tests.income),
   optionalAmount (b.map (·.incomeAfterDividends)),
   amountIf ok x.netGain,
   instructionIf ok "No loss deduction under §§24416 or 24416.1.",
   instructionIf ok "Omit §§24402, 24406, 24410 and 25106 deductions.",
   amountIf ok (Funds.paid x + x.gainsPaid + dividendInterestPaid q),
   optionalAmount (b.map (·.separateGainBase)),
   amountIf ok q.interestExemptIfIndividual,
   amountIf ok (netExemptInterest q),
   instructionIf ok "Omit §852(b)(5)(B) shareholder treatment.",
   instructionIf ok "Test §854 limits under §§24402, 24406, 24410 and 25106.",
   instructionIf ok "Use §17145(a) for §852(g)(1)(A)."]

def investmentBaseTrial (n : Nat) : RegulatedCompanyBase :=
  ⟨gainsRetained 10000,true,28000,1200,n,23000⟩

theorem income_exemption_caps_at_net_interest :
    dividendInterestPaid (investmentBaseTrial 26000) = 23000 ∧
    (ricInterestBill (investmentBaseTrial 26800)).isSome ∧
    (ricInterestBill (investmentBaseTrial 26801)).isNone := by decide +kernel

def reitIncomeHere (p : Funds.LeaseReturn) : List Finding :=
  let met := Funds.meetsTrust p
  let ok := met && Funds.saleReturnValid p
  let b := Funds.reitBill true p
  [instructionIf met "Federal distribution compliance suffices." ++
     reviewIf (!ok) "Verify status, distribution test, cost and sales.",
   instructionIf ok "Omit §857(b)(1).",
   amountIf ok b.regularTax ++ amountIf ok b.total,
   amountIf ok b.regularBase,
   instructionIf ok "Deny the §24402 deduction.",
   amountIf ok p.eligibleForeclosureNet,
   instructionIf ok "Omit the deduction under §857(b)(2)(E).",
   amountIf (ok && Funds.prohibited p.realPropertyInventorySale) p.realPropertyInventorySale.gain,
   instructionIf ok "No special capital gains rate.",
   amountIf ok b.foreclosureTax,
   instructionIf ok "No §857(b)(5) failure tax.",
   amountIf ok b.taxOnProhibited,
   amountIf ok b.cureAndRedetermination,
   instructionIf ok "Apply dividend restrictions to §§24402, 24406, 24410 and 25106.",
   instructionIf ok "Apply the post-1986 clarification."]

def eighthSale := Funds.soldHouse 8 2000000 false

theorem prohibited_gain_changes_tax_base :
    Funds.saleReturnValid eighthSale ∧ Funds.meetsTrust eighthSale ∧
    (Funds.reitBill false eighthSale).taxOnProhibited = 50000 ∧
    (Funds.reitBill true eighthSale).regularBase = 50000 ∧
    (Funds.reitBill true eighthSale).taxOnProhibited = 0 := by decide +kernel

def localForeclosure (x : TenantService × Funds.Foreclosed) : List Finding :=
  let q := seizedAsset x.2
  let n := disallowedRents true x.1
  [shareIf n.isSome (n.getD 0) 2 ++ reviewIf n.isNone "Verify the service income floor and amounts from the property.",
   instructionIf (q == .federalElectionBinds) "Federal election binds California." ++
     instructionIf (q == .propertyOutsideGraceOrOtherConditions) "Property outside qualifying terms.",
   instructionIf (q == .revokedNoSubsequentStateElection) "Federal revocation binds and prevents a later separate election.",
   instructionIf (q == .unavailableWithoutFederalElection) "Foreclosure treatment barred without federal election."]

def bindingTrustEvent (x : TrustElection) : List Finding :=
  let r := trustAction x
  let action := r.boundElectionActionInParts10_10_2and11
  [instructionIf r.recognizedInState "Same-year REIT for Parts 10, 10.2 and 11.",
   instructionIf (!r.recognizedInState) "State-only REIT qualification barred.",
   instructionIf (action == some .elected) "Federal election binds.",
   instructionIf (action == some .terminated || action == some .revoked) "Federal termination or revocation binds.",
   instructionIf r.federalQualificationPenaltyExcluded "Omit §856(g)(5)(C).",
   instructionIf (linked x) "Election first effective from 2001.",
   instructionIf (x.yearBeginning ≥ 2005) "Penalty exception effective."]

structure FederalReitPenalties where
  firstDay : Nat
  imposedBase : Nat
  imposedSupplement : Nat
  excusedBaseBySecretary : Bool
  excusedSupplementBySecretary : Bool
  deriving Repr, ToJson, FromJson

def reitPenaltyRows (x : FederalReitPenalties) : List Finding :=
  let current := x.firstDay ≥ 19980101
  let assessment := fun (n : Nat) (excused : Bool) =>
    amountIf current (if excused then 0 else n) ++
    instructionIf (current && !excused && n > 0) "Deemed state failure. Pay the federal amount on notice and demand as tax."
  [assessment x.imposedBase x.excusedBaseBySecretary,
   instructionIf (current && x.excusedBaseBySecretary) "Treasury reasonable-cause determination bars the base penalty.",
   assessment x.imposedSupplement x.excusedSupplementBySecretary,
   instructionIf (current && x.excusedSupplementBySecretary) "Treasury reasonable-cause determination bars the additional penalty.",
   reviewIf (x.firstDay > 19970805 && !current) "Apply the earlier penalty version.",
   instructionIf current "Apply the amended version."]

def stateSpecialSecuritization (legacy : Bool) : List Finding :=
  [amountIf legacy 800,instructionIf legacy "Apply state deficiency procedures to the §23153 charge."]

def mortgageAmendmentRows (x : Funds.Amendment) : List Finding :=
  [instructionIf (x == .conformingCAREScrossReference) "Exclude the CARES Act change to §860E(a)(3)(B).",
   instructionIf (x == .inflationActAMTreference) "Exclude the IRA change to §860E(a)(4)."]
end TaxLaw.CorporateEarningsLaw
