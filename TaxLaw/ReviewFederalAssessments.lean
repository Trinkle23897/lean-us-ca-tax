import TaxLaw.ReviewFederalBasics
import TaxLaw.AnnualEmploymentBases
import TaxLaw.OtherLimitationRules
import TaxLaw.ClaimableRefundWindows
import TaxLaw.AccessToDistrictCourt

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (ProsecutionDates finalProsecutionDay filedComplaint RecoverableTax
  deemedDue deemedPayment timelyLostDollars PublicRecovery officialRefundValue)
open IncomeDeductionsLaw (EarningsYear)

/-- §1402(b). The ordinary wage bucket excludes the two additional buckets. -/
structure CorrectionYear where
  year : EarningsYear
  affiliateWages3121l : Nat
  railroadPay3201or3211 : Nat
  deriving Repr, ToJson, FromJson

def withCoveredPay (x : CorrectionYear) : EarningsYear :=
  { x.year with socialWages := x.year.socialWages + x.affiliateWages3121l + x.railroadPay3201or3211 }

def correctionExample : CorrectionYear :=
  let year : EarningsYear := {
    year := 2025, filing := .single,
    scope := ⟨false,false,false,false⟩, receipts := [⟨.operation,.trade162,20000,false⟩],
    selected := 0, election := ⟨false,false,0,0,0,0,0,0,0⟩,
    socialWages := 170000, medicareWages := 170000 }
  ⟨year,4000,2100⟩

def correctionBases : Rule := follow "§1402(b) earnings year and covered remuneration"
  (fun x : CorrectionYear =>
    let y := withCoveredPay x
    withFact "Supported year (2025/2026), self-employment method and agreement amounts"
      y.result fun a =>
        [give (.units "§1402(b)(1) wages, dollars" y.socialWages),
         give (.units "§1401(a) SE base, 1/30000 dollar" a.ss30k),
         give (.units "§1401(b) SE base, 1/30000 dollar" a.medicare30k)]) correctionExample

theorem covered_pay_uses_remaining_base :
    ((withCoveredPay correctionExample).result.map (fun a => (a.ss30k,a.medicare30k))) =
      some (0,18470*30000) ∧
    ((withCoveredPay {correctionExample with railroadPay3201or3211 := 2099}).result.map
      (fun a => a.ss30k)) = some 30000 := by decide +kernel

inductive ClockEvent where
  | filed (actual : Date)
  | paid (deposit : Remedy.Deposit)
  | otherAct (completed : Date)
  deriving Repr, ToJson, FromJson

def occurrence (tax : RecoverableTax) (event : ClockEvent) : Option Date := do
  match event with
  | .otherAct d => guard d.valid; return d
  | .filed d =>
    guard (d.valid && tax.taxClose.valid && (deemedDue tax).valid)
    return Remedy.laterDate (deemedDue tax) d
  | .paid p =>
    guard (p.actual.valid && tax.taxClose.valid && (deemedDue tax).valid)
    return deemedPayment tax true p

def offenseEnd (tax : RecoverableTax) (event : ClockEvent) (p : ProsecutionDates) := do
  let d ← occurrence tax event
  finalProsecutionDay { p with deemedOccurrence := d }

def prosecutionClock : Rule :=
  follow "Act completing the offense, §6513 return or payment dates and §6531 exclusions"
    (fun (tax,event,p) =>
      reportedDate "Actual filing, payment or completion and unextended due date" (occurrence tax event) ++
      reportedDate "Valid tolling periods and complaint date" (offenseEnd tax event p))
    (timelyLostDollars,ClockEvent.filed ⟨2026,2,2⟩, {filedComplaint with complaint := none})

theorem filing_date_controls_early_and_late :
    let p := { filedComplaint with complaint := none, charge := .falseStatement }
    offenseEnd timelyLostDollars (.filed ⟨2026,2,1⟩) p = some ⟨2032,4,15⟩ ∧
    offenseEnd timelyLostDollars (.filed ⟨2026,10,15⟩) p = some ⟨2032,10,15⟩ ∧
    offenseEnd timelyLostDollars (.otherAct ⟨2026,2,1⟩) p = some ⟨2032,2,1⟩ := by decide +kernel

inductive CandidateCost where
  | campaignIntervention | personalServices | travel | surveyOrMaterials
  | publicityOrFundraising | primarilyBenefitsIndividual | unrelated
  deriving Repr, ToJson, FromJson, DecidableEq
inductive CharityOffice where
  | officerDirectorTrusteeOrSimilar | employee (responsibleForItem : Bool) | other
  deriving Repr, ToJson, FromJson

structure CampaignItem where
  described501c3DisregardingSpending : Bool
  exempt501aDisregardingSpending : Bool
  formedPrimarilyToPromoteCandidacy : Bool
  controlledByCandidate : Bool
  primarilyUsedToPromoteCandidacy : Bool
  cost : CandidateCost
  paidOrIncurredCents : Nat
  office : CharityOffice
  deriving Repr, ToJson, FromJson

def charity4955 (x : CampaignItem) :=
  x.described501c3DisregardingSpending && x.exempt501aDisregardingSpending

def expenditure4955 (x : CampaignItem) :=
  let promoter := x.formedPrimarilyToPromoteCandidacy ||
    (x.controlledByCandidate && x.primarilyUsedToPromoteCandidacy)
  charity4955 x && x.paidOrIncurredCents > 0 &&
    (x.cost == .campaignIntervention || (promoter && x.cost != .unrelated))

def manager4955 : CharityOffice → Bool
  | .officerDirectorTrusteeOrSimilar => true
  | .employee responsible => responsible
  | .other => false

def charityExample : CampaignItem := ⟨true,true,false,true,true,.surveyOrMaterials,20000,.employee true⟩

def charitySpending (manager : Bool) : Rule :=
  follow "Charitable status before expenditure, candidate costs and management role"
    (fun x =>
      [test "§501(c)(3) organization under §4955" (charity4955 x),
       test "§4955(d) political expenditure" (expenditure4955 x),
       whenTrue (expenditure4955 x) (.cents x.paidOrIncurredCents)] ++
      if manager then [test "§4955(f)(2) organization manager" (manager4955 x.office)] else [])
    charityExample

theorem control_alone_insufficient :
    expenditure4955 charityExample ∧
    expenditure4955 {charityExample with primarilyUsedToPromoteCandidacy := false} = false ∧
    expenditure4955 {charityExample with
      primarilyUsedToPromoteCandidacy := false, cost := .campaignIntervention} ∧ manager4955 (.employee false) = false := by decide +kernel

structure StampRule where
  adhesive : Bool
  forSaleByDesignatedDepositary : Bool
  secretaryFindsSafekeepingOrPreventingIllegalUseNecessary : Bool
  deriving Repr, ToJson, FromJson

def stampRuleAllowed (x : StampRule) := x.adhesive && x.forSaleByDesignatedDepositary &&
  x.secretaryFindsSafekeepingOrPreventingIllegalUseNecessary

def stampRegulations : Rule := follow "§6802(2) stamps and the Secretary's finding of need"
  (fun x => [whenTrue (stampRuleAllowed x)
    (.right "Secretary may prescribe safekeeping or anti-misuse regulations for these stamps")])
  ⟨true,true,true⟩

theorem stamp_depositary_required (x : StampRule) (h : !x.forSaleByDesignatedDepositary) :
    stampRuleAllowed x = false := by simp_all [stampRuleAllowed]

structure FamilyAllowance where
  monthlyMeansIfScheduleUsedCents : Nat
  documentedMonthlyBasicExpensesCents : Nat
  deriving Repr, ToJson, FromJson

def shortfall (f : FamilyAllowance) :=
  f.documentedMonthlyBasicExpensesCents - f.monthlyMeansIfScheduleUsedCents

def livingTerms (f : Option FamilyAllowance) : Findings :=
  [give (.duty "Secretary prescribes adequacy and acceptance guidelines for compromise officers"),
   give (.duty "Develop and publish national and local allowances for adequate basic living expenses"),
   give (.duty "Consider whether the schedules are appropriate for this taxpayer")] ++
  withFact "Means after scheduled allowances and actual basic living expenses" f fun x =>
    [give (.units "Monthly basic-living shortfall in cents" (shortfall x)),
     whenTrue (shortfall x > 0) (.barred "Apply schedules to the extent of the shortfall")]

def livingAllowance : Rule := rule livingTerms (some ⟨300000,320000⟩)

theorem shortfall_exact (f : FamilyAllowance) :
    shortfall f > 0 ↔ f.monthlyMeansIfScheduleUsedCents < f.documentedMonthlyBasicExpensesCents := by
  unfold shortfall
  omega

theorem unknown_living_expenses_retain_duties :
    (livingTerms none).length = 4 ∧
    ((livingTerms none).map judge)[3]? =
      some (.enacted (.missing "Means after scheduled allowances and actual basic living expenses")) :=
  by decide +kernel

inductive RecordForm where
  | taxInformationReturn | estimatedDeclaration | refundClaim | amendmentOrAttachment
  | dataOnReturnOrPossibleLiability | determinationOrBackground (openUnder6110 : Bool)
  | advancePricingOrBackground | closingAgreementOrBackground | other
  deriving Repr, ToJson, FromJson

structure InspectedRecord where
  form : RecordForm
  filedUnderTitleWithSecretary : Bool
  handledBySecretaryRegardingReturnOrLiability : Bool
  directlyOrIndirectlyIdentifiable : Bool
  examined : Bool
  deriving Repr, ToJson, FromJson

def filedRecord (x : InspectedRecord) :=
  match x.form with
  | .taxInformationReturn | .estimatedDeclaration | .refundClaim | .amendmentOrAttachment =>
    x.filedUnderTitleWithSecretary
  | _ => false

def information6103 (x : InspectedRecord) :=
  x.directlyOrIndirectlyIdentifiable && (match x.form with
    | .determinationOrBackground publicAccess => !publicAccess
    | .advancePricingOrBackground | .closingAgreementOrBackground => true
    | _ => filedRecord x || x.handledBySecretaryRegardingReturnOrLiability)

def inspection6103 (x : InspectedRecord) :=
  x.examined && (filedRecord x || information6103 x)

def inspectDefinition : Rule := follow "Filing, Treasury records, identifiability and examination"
  (fun x => [test "Return" (filedRecord x), test "Return information" (information6103 x),
    test "Inspection" (inspection6103 x)])
  ⟨.dataOnReturnOrPossibleLiability,false,true,true,true⟩

theorem anonymous_information_excluded (x : InspectedRecord)
    (a : !x.directlyOrIndirectlyIdentifiable) (b : !filedRecord x) :
    inspection6103 x = false := by simp_all [inspection6103, information6103]

structure SeizureCost where
  seizedBeforeProcess : Bool
  seizureCostCents : Nat
  deriving Repr, ToJson, FromJson

def seizureTerms (x : SeizureCost) : Findings :=
  [whenTrue x.seizedBeforeProcess (.right "Court may tax costs of seizure before process issues"),
   whenTrue x.seizedBeforeProcess (.cents x.seizureCostCents)]

def processCosts : Rule := follow "Timing relative to process and costs of seizure"
  seizureTerms ⟨true,12500⟩

theorem later_seizure_outside_cost_clause (n : Nat) :
    (seizureTerms ⟨false,n⟩).map judge = [.unmet,.unmet] := rfl

inductive PassportOfficer where
  | commissioner | deputyServicesAndEnforcement | operatingDivisionCommissioner | other
  deriving Repr, ToJson, FromJson, DecidableEq

def certificationAuthority (officer : PassportOfficer) (fromCommissioner : Bool) :=
  officer == .commissioner || (fromCommissioner &&
    (officer == .deputyServicesAndEnforcement || officer == .operatingDivisionCommissioner))

def certificationOfficer : Rule := follow "Acting officer and direct delegation from Commissioner"
  (fun (o,d) => [test "May certify or reverse under §7345(a),(c)" (certificationAuthority o d)])
  (PassportOfficer.operatingDivisionCommissioner,true)

theorem no_passport_subdelegation :
    certificationAuthority .other true = false ∧
    certificationAuthority .deputyServicesAndEnforcement false = false ∧
    certificationAuthority .commissioner false := by decide +kernel

def repayment (federalOfficerOrEmployee : Bool) (x : PublicRecovery) :=
  if federalOfficerOrEmployee then
    match officialRefundValue x with
    | .reimburse n => n
    | _ => 0
  else 0

def officerRepayment : Rule := follow "Federal officer or employee, court recovery, costs in dollars"
  (fun (f,x) => [whenTrue (f && (x.taxRecovery || x.officialDuty))
    (.right "Secretary may repay qualifying court recoveries and expenses subject to Treasury regulations"),
    give (.units "§7423 authorized repayment, dollars" (repayment f x))])
  (true, (⟨true,false,4100,300⟩ : PublicRecovery))

theorem officer_recovery_single_count (n c : Nat) :
    repayment true ⟨true,true,n,c⟩ = n+c ∧
    repayment false ⟨true,true,n,c⟩ = 0 := ⟨rfl,rfl⟩

end TaxLaw.ReviewFederal
