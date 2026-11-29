import TaxLaw.PrepaidCharges
namespace TaxLaw.Telephone
open SourceReading Procedure Merchants Lean
def determined (cost balance projectedLineMonths ceiling : Nat) :=
 if projectedLineMonths==0 then none else
  some (min (cost-balance) (ceiling*projectedLineMonths),projectedLineMonths)
def pay (appropriated eligible : Bool) (billed reimbursed maximum : Nat) :=
 if appropriated && eligible then min billed maximum-reimbursed else 0
theorem no_overlap (a b : Bool) (cost claimed cap : Nat) (h : cost≤claimed) :
 pay a b cost claimed cap=0 := by unfold pay; split <;> omega
def collect_41021 : Article "CA:41021" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (billedBySupplier,billsCollected,linesDue,alreadyThisMonth) := q
    if billedBySupplier && billsCollected then linesDue-alreadyThisMonth else 0)⟩
def combined_41022 : Article "CA:41022" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (separatelyStated,electedCombined,correct911988Label,remittedSeparately) := q
    (separatelyStated || (electedCombined && correct911988Label)) && remittedSeparately)⟩
def excess_41023 : Article "CA:41023" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Date × Date =>
    let (required,excess,refunded,originalPaid,creditClaim) := q
    (required+(excess-refunded),if creditClaim.stamp≤(months originalPaid 36).stamp then min excess refunded else 0))⟩
def uncollected_41024 : Article "CA:41024" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (paidStateOrRegisteredSupplier,supplierUnremitted,refusalOfSingleUserCumCents) := q
    (paidStateOrRegisteredSupplier,supplierUnremitted,refusalOfSingleUserCumCents≥300))⟩
def estimates_41030 : Article "CA:41030" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Nat × Nat =>
    let (year,cost911,available911,cost988,available988,projected) := q
    (determined cost911 available911 projected 80,if year<2023 then none else if year≤2024 then some (8,1) else determined cost988 available988 projected 30))⟩
def calendar_41031 : Article "CA:41031" :=
  ⟨onFacts (fun taxYear : Nat => (California.Date.mk (taxYear-1) 10 1,California.Date.mk taxYear 1 1))⟩
def notify_41032 : Article "CA:41032" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (registeredSellerOrServiceSupplier,notifiedByOES) := q
    registeredSellerOrServiceSupplier && notifiedByOES)⟩
def enroll_41040 : Article "CA:41040" :=
  ⟨onFacts (fun subjectSupplierOrSellerHere : Bool => subjectSupplierOrSellerHere)⟩
def bond_41041 : Article "CA:41041" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (necessary,earlierCompliantExceptionStillMet,quarterly,estimatedAverage,compliantMonths) := q
    (if necessary && !earlierCompliantExceptionStillMet then (if quarterly then 2 else 3)*estimatedAverage else 0,compliantMonths≥36))⟩
def joint_41045 : Article "CA:41045" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (practicable,prepaid41028) := q
    practicable && !prepaid41028)⟩
def prohibited_41128 : Article "CA:41128" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (wouldAlterServiceTerms,beyondImposingCharges) := q
    wouldAlterServiceTerms && beyondImposingCharges)⟩
def retain_41129 : Article "CA:41129" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (supplierOrSellerInState,formAsRequired) := q
    supplierOrSellerInState && !formAsRequired)⟩
def audit_41130 : Article "CA:41130" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (authorized,properNotification,reasonableTime) := q
    authorized && properNotification && reasonableTime)⟩
def access_41131 : Article "CA:41131" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (cpucOrDesignatedRegulatorOperatorOwner,recordsPertain) := q
    cpucOrDesignatedRegulatorOperatorOwner && recordsPertain)⟩
def destinations_41135 : Article "CA:41135" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (collected911,collected988) := q
    (("State Emergency Telephone Number",collected911),("988 State Suicide and Behavioral Health Crisis Services Fund",collected988)))⟩
def publicUse_41136 : Article "CA:41136" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (appropriated,specifiedExclusivePurpose) := q
    appropriated && specifiedExclusivePurpose)⟩
def trust_41136_1 : Article "CA:41136.1" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (fund,appropriated41136) := q
    fund-appropriated41136)⟩
def reimburse_41137 : Article "CA:41137" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat =>
    let (appropriated,supplierBillEligible,billed,alreadyCovered,approvedOrTariffCeiling) := q
    pay appropriated supplierBillEligible billed alreadyCovered approvedOrTariffCeiling)⟩
def reimburse_41137_1 : Article "CA:41137.1" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat =>
    let (appropriated,localIncrementalOrReimbursement,billed,alreadyCovered,approvedOrTariffCeiling) := q
    pay appropriated localIncrementalOrReimbursement billed alreadyCovered approvedOrTariffCeiling)⟩
def reimburse_41138 : Article "CA:41138" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat =>
    let (appropriated,negotiatedAndApproved,billed,alreadyCovered,approvedOrTariffCeiling) := q
    pay appropriated negotiatedAndApproved billed alreadyCovered approvedOrTariffCeiling)⟩
def reimburse_41140 : Article "CA:41140" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat =>
    let (appropriated,eligiblePriorAgencyCosts,billed,alreadyCovered,approvedOrTariffCeiling) := q
    pay appropriated eligiblePriorAgencyCosts billed alreadyCovered approvedOrTariffCeiling)⟩
def reimburse_41141 : Article "CA:41141" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat =>
    let (appropriated,localClaimEligible,billed,alreadyCovered,approvedOrTariffCeiling) := q
    pay appropriated localClaimEligible billed alreadyCovered approvedOrTariffCeiling)⟩
def firstFiscal_41139 : Article "CA:41139" :=
  ⟨onFacts (fun q : Bool × Bool × Date =>
    let (funded,approved,submitted) := q
    if funded && approved && submitted.stamp≤19760701 then some 1977 else none)⟩
def noAppropriation_41142 : Article "CA:41142" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (specifiedAppropriationFailure,sinceAdequatelyRestored) := q
    specifiedAppropriationFailure && !sinceAdequatelyRestored)⟩
def omissions_41143 : Article "CA:41143" :=
  ⟨Utilities.reports_40186.rule⟩
def enhanced_41143_4 : Article "CA:41143.4" :=
  ⟨Stamped.enhanced_30480.rule⟩
def certificate_41144 : Article "CA:41144" :=
  ⟨Utilities.evidence_40191.rule⟩
def purpose_41150 : Article "CA:41150" :=
  ⟨CivicProperty.institution "Legislative finding on access-line financing of emergency and crisis response services."⟩
def equity_41152 : Article "CA:41152" :=
  ⟨CivicProperty.institution "Support for emergency services should be equitable, nondiscriminatory and competitively neutral."⟩
end TaxLaw.Telephone
