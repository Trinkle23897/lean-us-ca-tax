import TaxLaw.ReturnRecipients
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
inductive DisclosureAnswer where
  | instruction (what : String)
  | review (question : String)
  | sumCents (amount : Int)
  | fiscalLabel (year : Nat)
  | people (number : Nat)
  | due (whenDue : Date)
  deriving Repr, DecidableEq, ToJson
def recordRow (b : Bool) (msg : String) := [clause b False (DisclosureAnswer.instruction msg)]

structure TaxStatistic where
  adjustedGrossCents : Int
  preferenceItemsCents : Nat
  investmentExpenseCents : Nat
  investmentIncomeCents : Nat
  afterCreditsIncomeTaxDueCents : Nat
  taxPaidCents : Nat
  inHighIncomeReportingClass : Bool
  deriving Repr, ToJson, FromJson
def reportedTotalIncome (q : TaxStatistic) :=
  DataSharing.highIncome q.adjustedGrossCents q.preferenceItemsCents q.investmentExpenseCents q.investmentIncomeCents
def reportedZeroTax (q : TaxStatistic) := reportedTotalIncome q > 20000000 && q.afterCreditsIncomeTaxDueCents == 0
structure HighIncomeReport where
  publishYear : Nat
  individualReturns : List TaxStatistic
  deriving Repr, ToJson, FromJson
def annualStatisticsRows (src : String) (q : HighIncomeReport) : Plan DisclosureAnswer :=
  let report := q.publishYear ≥ 1978
  let all := q.individualReturns.filter fun s => s.inHighIncomeReportingClass || reportedTotalIncome s > 20000000
  let n := (all.filter reportedZeroTax).length
  ⟨src,[recordRow report "Publish high-income individual tax statistics. Aggregate total income and tax paid for these records follow." ++
      [clause report False (.due ⟨q.publishYear,12,31⟩),
       clause report False (.sumCents (all.map reportedTotalIncome).sum),
       clause report False (.sumCents (Int.ofNat (all.map (·.taxPaidCents)).sum))],
    recordRow report "Include the count above $200,000 with zero tax after credits, and their deductions, exclusions or credits used." ++
      [clause report False (.people n)]]⟩
def publicIncomeCase : TaxStatistic := ⟨19900001,200000,250000,100000,0,0,true⟩
theorem high_income_strict_boundary :
    reportedZeroTax publicIncomeCase ∧ !reportedZeroTax {publicIncomeCase with adjustedGrossCents := 19900000} ∧
    !reportedZeroTax {publicIncomeCase with afterCreditsIncomeTaxDueCents := 1} := by decide +kernel

structure FamilyForVerification where
  -- Counts of distinct additional people exclude the applicant and any spouse or partner.
  spouseOrRegisteredPartner : Bool
  additionalFederalDeductionIndividuals : Nat
  additionalFamily36BOrDependent152Individuals : Nat
  reportedFamilySize : Nat
  deriving Repr, ToJson, FromJson
def familyBase (p : FamilyForVerification) := if p.spouseOrRegisteredPartner then 2 else 1
def householdVerificationSize (p : FamilyForVerification) := familyBase p+p.additionalFederalDeductionIndividuals
def familyVerificationSize (p : FamilyForVerification) := familyBase p+p.additionalFamily36BOrDependent152Individuals
structure VerificationYear where
  year : Nat
  -- Household amounts for section 19548.2, individual amounts for the other exchanges.
  federalAGIReportedToStateCents : Int
  californiaAGICents : Int
  ftbAdjustedAGICents : Option Int
  exemptInterestCents : Nat
  exemptSocialSecurityCents : Nat
  foreignEarnedBeforeHousingDeductionAddBackCents : Nat
  deducted911HousingCents : Nat
  family : FamilyForVerification
  deriving Repr, ToJson, FromJson
def foreignVerificationAmount (q : VerificationYear) :=
  q.foreignEarnedBeforeHousingDeductionAddBackCents + q.deducted911HousingCents
inductive MeansTestAgency where
  | publicHealth120962 | scholarshare69980 | treasurerForHOPE | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure MeansVerification where
  verificationDate : Date
  agency : MeansTestAgency
  coveredApplicantRecipientOrParticipant : Bool
  statutoryEligibilityPurpose : Bool
  necessaryDataOnly : Bool
  agreementOrDataInterface : Bool
  receivedFromAgencyForThisPerson : Bool
  records : List VerificationYear
  federallyProtectedTaxInformation : Bool
  staffAccessToConfidentialHealthRecords : Bool
  currentAnnualSignedAgreement : Bool
  recipientProposesOtherUse : Bool
  exchangeComplete : Bool
  deriving Repr, ToJson, FromJson
def verificationProgram : String → MeansTestAgency
  | "19548.2" => .publicHealth120962 | "19548.3" => .scholarshare69980 | _ => .treasurerForHOPE
def verificationVersion (src : String) (d : Date) :=
  let start := if src == "19548.2" then 20260101 else if src == "19548.3" then 20170916 else 20250101
  d.valid && d.stamp ≥ start
def coveredVerification (src : String) (x : MeansVerification) :=
  verificationVersion src x.verificationDate && verificationProgram src == x.agency &&
    x.coveredApplicantRecipientOrParticipant && x.statutoryEligibilityPurpose &&
    (src != "19551.6" || (x.agreementOrDataInterface && x.necessaryDataOnly))
def recentRecordLabel (x : MeansVerification) :=
  ((x.records.map (·.year)).filter (· ≤ x.verificationDate.year)).foldl max 0
def uniqueVerificationYear (x : MeansVerification) (year : Nat) : Option VerificationYear :=
  match x.records.filter (fun r => r.year == year && year > 0) with
  | [only] => some only
  | _ => none
def latestVerification (src : String) (x : MeansVerification) :=
  let staffReady := src != "19548.2" || !x.staffAccessToConfidentialHealthRecords || x.currentAnnualSignedAgreement
  if coveredVerification src x && x.receivedFromAgencyForThisPerson && staffReady && !x.federallyProtectedTaxInformation then
    uniqueVerificationYear x (recentRecordLabel x)
  else none
def annualAmountRow (v : Option VerificationYear) (label : String) (amount : VerificationYear → Int) :=
  recordRow v.isSome label ++ [clause v.isSome False (.sumCents ((v.map amount).getD 0))]
def meansTestRows (src : String) (x : MeansVerification) : Plan DisclosureAnswer :=
  let ok := coveredVerification src x
  let applicable := verificationVersion src x.verificationDate
  let received := applicable && verificationProgram src == x.agency && x.receivedFromAgencyForThisPerson
  let data := latestVerification src x
  let ya := recentRecordLabel x
  let yb := ya-1
  let recent := [clause data.isSome False (DisclosureAnswer.fiscalLabel ya),
    clause (ok && received && data.isNone) False (.review "Check availability, matching taxpayer, tax year and data provenance."),
    clause (!applicable) False (.review "Check the statutory version for this verification date.")]
  let endRow := recordRow (received && x.exchangeComplete) "FTB must return or destroy all information received from the originating agency."
  let agi := annualAmountRow data "Federal AGI as reported by taxpayer to FTB." (·.federalAGIReportedToStateCents)
  if src == "19551.6" then
    let previous := data.bind (fun _ => uniqueVerificationYear x yb)
    ⟨src,[
      recordRow ok "Treasurer must send HOPE eligibility data by agreement or interface for this sole purpose.",
      recordRow ok "Limit to necessary information, including name, ITIN or SSN, birth date and income verification details.",
      agi ++ annualAmountRow previous "Prior year federal AGI as reported to FTB." (·.federalAGIReportedToStateCents),
      recordRow data.isSome "FTB must respond by agreement or interface for this matching individual.",
      recent ++ [clause previous.isSome False (.fiscalLabel yb),
        clause (data.isSome && previous.isNone) False (.review "Check availability of the immediately preceding tax year.")],
      recordRow applicable "FTB may not disclose federal tax information.",
      recordRow received "Section 19542 governs the reply to the Treasurer.",
      recordRow received "Treasurer and current or former personnel may use or disclose only for HOPE eligibility." ++
        recordRow (received && x.recipientProposesOtherUse) "This other use is prohibited.",endRow]⟩
  else
    let health := src == "19548.2"
    let core := [
      recordRow ok (if health then "Public Health must send the name and ITIN or SSN for statutory income verification."
        else "Scholarshare must send the participant's name and ITIN or SSN for program income eligibility."),
      recordRow (ok && received) "FTB must provide the specified data to the originating agency.",
      agi,annualAmountRow data "California AGI as reported or adjusted by FTB." (fun y => y.ftbAdjustedAGICents.getD y.californiaAGICents)]
    let count := fun (f : FamilyForVerification → Nat) =>
      [clause data.isSome False (DisclosureAnswer.people ((data.map fun y => f y.family).getD 0))]
    let identifiers := recordRow data.isSome "Use the most recent year available. Include first and last name, date of birth and ITIN or SSN." ++ recent
    let access := applicable && x.staffAccessToConfidentialHealthRecords
    let healthRows := [
      annualAmountRow data "Household exempt interest." (fun y => ↑y.exemptInterestCents),
      annualAmountRow data "Household exempt social security benefits." (fun y => ↑y.exemptSocialSecurityCents),
      annualAmountRow data "Household foreign earned income." (fun y => ↑(foreignVerificationAmount y)),
      recordRow data.isSome "Household family size reported to FTB." ++ count (·.reportedFamilySize),identifiers,
      recordRow received "Confidential public health records subject to HSC sections 121035 and 121025(d) and (e).",
      recordRow access "Before access, FTB staff and contractors must annually sign a Public Health agreement covering HSC penalties and breach reporting. Public Health reviews it annually." ++
        recordRow (access && !x.currentAnnualSignedAgreement) "Obtain the signed agreement before access.",
      endRow,recordRow data.isSome "Include housing expenses deducted under IRC section 911.",
      recordRow data.isSome "Household includes applicant or recipient, spouse or registered partner and other federal deduction subjects of either." ++ count householdVerificationSize,
      recordRow data.isSome "Family under IRC section 36B(d)(1) includes either spouse or registered partner and section 152 dependents of either." ++ count familyVerificationSize ++
        [clause (data.any fun y => familyVerificationSize y.family != y.family.reportedFamilySize) False
          (.review "Reconcile reported family size with the statutory count.")]]
    ⟨src,core ++ if health then healthRows else [identifiers,endRow]⟩
def meansTestExample (src : String) : MeansVerification :=
  let year : VerificationYear := ⟨2024,4600000,4500000,some 4550000,12000,10000,400000,70000,⟨true,0,1,3⟩⟩
  ⟨⟨2026,1,1⟩,verificationProgram src,true,true,true,true,true,[year,{year with year := 2023}],false,src=="19548.2",true,false,true⟩
theorem latest_data_and_household :
    let x := meansTestExample "19548.2"
    let r := latestVerification "19548.2" x
    r.map (·.year) = some 2024 ∧ r.map foreignVerificationAmount = some 470000 ∧
    r.map (fun y => householdVerificationSize y.family) = some 2 ∧
    r.map (fun y => familyVerificationSize y.family) = some 3 ∧
    (latestVerification "19548.3" x).isNone ∧
    (latestVerification "19548.2" {x with currentAnnualSignedAgreement := false}).isNone ∧
    (latestVerification "19548.2" {x with verificationDate := ⟨2025,12,31⟩}).isNone := by decide +kernel
theorem hope_excludes_federal_records (x : MeansVerification) (h : x.federallyProtectedTaxInformation) :
    latestVerification "19551.6" x = none := by simp [latestVerification,h]
end TaxLaw.StateProcedureLaw
