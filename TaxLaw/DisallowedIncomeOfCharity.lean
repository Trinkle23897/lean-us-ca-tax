import TaxLaw.PrivateFoundationInCalifornia

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw

def planTransactionsScope (x : UnderReview) : List Finding :=
  let out := fun (test : Bool) => instructionIf (x.category != .other && test) "Statutory exception applies."
  [instructionIf (subjectPlan x) "Apply §§23736.1 through 23736.4.",
   out (x.religious && !x.trust),out x.regularFacultyCurriculumAndEnrolledAttendance,
   out x.usualSubstantialPublicOrGovSupportExcludingExemptFunctionReceipts,
   out x.operatedSupervisedControlledOrPrincipallySupportedByExcludedReligiousNontrust,
   out x.principalMedicalHospitalCareEducationOrResearch]

def actionRow : TaxExempt.Action → Nat
  | .lend .. => 1 | .pay .. => 2 | .preferentialService => 3
  | .substantialPurchase .. => 4 | .substantialSale .. => 5 | .diversion _ => 6

def offeringRow : TaxExempt.Price → Nat
  | .registeredMarket _ | .otherMarket _ => 9
  | .underwritten .. => 10 | .directlyIssued _ => 11

def trustPlanRows (q : Proposed × Option PlanLoan) : List Finding :=
  let x := q.1
  let supplemental := isSupplemental x && subjectPlan x.organization
  let row := actionRow x.activity
  let reasonable := match x.activity with | .lend yes .. => yes | _ => false
  let note := match x.activity with | .lend _ _ r _ => r | _ => none
  let approval := match x.activity with | .lend _ _ _ a => a | _ => none
  let issued := supplemental && note.isSome
  let n := note.getD ⟨.registeredMarket 0,0,0,0,0,0,0⟩
  let accepted := issued && TaxExempt.acceptablePrice n.price n.source
  let price := fun (i : Nat) => amountIf (accepted && offeringRow n.source == i) n.price
  let employer := supplemental && approval.isSome
  let a := approval.getD ⟨false,0,0,0,0,false,0,0⟩
  let newLoan := employer && a.brandNewOrRenewed
  let valid := (!issued || (n.issueOutstanding > 0 && n.trustAssets > 0 &&
                   n.heldByTrust ≤ n.issueOutstanding && n.independentHoldings ≤ n.issueOutstanding &&
                   n.heldRelatedObligations ≤ n.trustAssets)) &&
               (!newLoan || (a.federallyBarredAsSecurity ≤ a.employerAssets &&
                 a.approvedInWriting ≤ a.independentTrustees && a.unsecuredDisregardingDeemedSecurity ≤ a.trustAssets))
  let bar := valid && prohibited x
  let applies := fun (i : Nat) => instructionIf (bar && row == i) "Prohibited transaction with a related person."
  let real := match q.2 with | some (.realty ..) => true | _ => false
  let amounts : Option (Nat × Nat × Nat) := match q.2 with
    | some (.trusts true _ p b f) => some (p,b,f)
    | _ => none
  let principal := (q.2.map indebtedness).getD 0
  [instructionIf bar "Apply the denial and timing rules of §§23736.2–4." ++
     reviewIf (!valid) "Check holdings, collateral, trustee approvals and totals.",
   applies 1,applies 2,applies 3,applies 4,applies 5,applies 6,
   instructionIf (issued && valid && TaxExempt.deemedSecurity n) "Adequately secured. Interest still tested.",
   amountIf accepted n.price,price 9,price 10,price 11,
   amountIf issued n.issueOutstanding,
   ratioIf (issued && valid && 4*n.heldByTrust ≤ n.issueOutstanding) n.heldByTrust n.issueOutstanding,
   ratioIf (issued && valid && n.issueOutstanding ≤ 2*n.independentHoldings) n.independentHoldings n.issueOutstanding,
   ratioIf (issued && valid && 4*n.heldRelatedObligations ≤ n.trustAssets) n.heldRelatedObligations n.trustAssets,
   amountIf real principal,
   amountIf (q.2.isSome && !real) principal,
   optionalAmount (amounts.map Prod.fst),optionalAmount (amounts.map (·.2.1)),optionalAmount (amounts.map (·.2.2)),
   instructionIf (employer && valid && reasonable && TaxExempt.employerException a) "Employer loan exception.",
   amountIf (newLoan && 2*a.federallyBarredAsSecurity > a.employerAssets) a.federallyBarredAsSecurity,
   countIf (newLoan && !a.previousRefusal && 2*a.approvedInWriting > a.independentTrustees) a.approvedInWriting,
   amountIf (newLoan && 4*a.unsecuredDisregardingDeemedSecurity ≤ a.trustAssets) a.unsecuredDisregardingDeemedSecurity,
   countIf newLoan (a.independentTrustees/2+1) ++
     instructionIf newLoan "Ignore deemed security in measuring unsecured employer loans."]

def accumulationByCharity (x : HeldIncome) : List Finding :=
  let r := retainedIncome x
  let ground := fun (b : Bool) => amountIf (r && b) (x.accumulatedThisAndPriorYears-x.paidOutByClose)
  [instructionIf (holdingBar x) "Deny charitable exemption for this taxable year.",
   ground x.remainingUnreasonableSizeOrDuration,ground x.remainingSubstantiallyDiverted,
   ground x.remainingInvestmentJeopardizesPurpose]

theorem one_more_related_bond_exceeds_limit :
    prohibited (relatedBond 25000) = false ∧ prohibited (relatedBond 25001) = true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
