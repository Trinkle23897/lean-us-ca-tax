import TaxLaw.IncomeTaxWages
import TaxLaw.AgencyPayrollCredit
import TaxLaw.HomePayroll
import TaxLaw.RailLevies

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for Payroll.Selling, Payroll.SaleContract
deriving instance Repr, ToJson, FromJson for Payroll.Referral, Payroll.Picture, Payroll.Agent

def sellerTreatment (x : Payroll.SaleContract) : CreditRows :=
  let exempt := Payroll.specialSeller x
  let realty := x.work == .licensedRealty
  let direct := x.work != .licensedRealty && x.work != .other
  let terms := x.substantiallyOutputBased && x.writtenFederalNonemployeeClause
  [[note exempt "Nonemployee rule for covered services"],
   [note exempt "Exclude worker from employee status"],
   [note exempt "Exclude service recipient from employer status"],
   [note terms "Output compensation and written federal tax terms"],
   [note (realty && terms) "Qualified real estate agent"],
   [note realty "Licensed sales agent"],
   [note (realty && x.substantiallyOutputBased) "Substantially all remuneration tied to sales or output"],
   [note (realty && x.writtenFederalNonemployeeClause) "Written federal nonemployee contract"],
   [note (direct && terms) "Direct seller"],
   [note direct "Covered distribution activity"],
   [note (x.work == .resaleAtHomeAllowedBasis) "Buy-sell, deposit-commission or approved basis for nonstore resale"],
   [note (x.work == .consumerAwayFromStore) "Sale or solicitation of consumer products outside permanent retail"],
   [note (x.work == .newsDelivery) "Delivery, distribution or directly related service"],
   [note (direct && x.substantiallyOutputBased) "Substantially all remuneration tied to output"],
   [note (direct && x.writtenFederalNonemployeeClause) "Written federal nonemployee contract"],
   [note x.forSubtitleAAnd401c1 "Preserve §401(c)(1) employee status for subtitle A"]]

def reclassifiedWorkerRows (x : Payroll.Reclassify) : CreditRows :=
  let ok := Payroll.useReduced x
  let raised := !x.compliedInformationWithOwnClassification && !x.reasonableCauseWithoutWillfulNeglect
  let a := Payroll.assessments x
  let fica := ok && a.ficaEmployeeCents.isSome
  [[payInCents ok a.unchangedEmployerFICACents,
    requireReview (!ok) "Determine ordinary liability with independently established worker classification"],
   [payInCents ok a.incomeCents, rateWhen (ok && !raised) 150],
   [payInCents fica (a.ficaEmployeeCents.getD 0), rateWhen (fica && !raised) 2000],
   [note raised "§6041(a), §6041A or §6051 compliance failure without reasonable cause relief"],
   [rateWhen (ok && raised) 300], [rateWhen (fica && raised) 4000],
   [note x.compliedInformationWithOwnClassification "Employer filed consistently with claimed nonemployee status"],
   [note x.disregardedIntentionally "Intentional disregard excludes reduced assessment"],
   [note ok "Determine liability for affected worker and wages"],
   [note ok "Special collection rules follow reduced assessment"],
   [note ok "Employee tax determined independently"],
   [note ok "Employer recovery from employee barred"],
   [note ok "Exclude §§3402(d) and 6521 relief"],
   [note x.withheldIncomeButNotFICA "Asymmetric omission excludes reduced assessment"],
   [note x.withheldIncomeButNotFICA "Income tax deducted and withheld"],
   [note x.withheldIncomeButNotFICA "Employee FICA omitted"],
   [note x.statutory3121d3 "Exclude subchapter A for statutory employee, even if also officer or common-law worker"]]

theorem information_failure_doubles_reduced_assessment :
    (Payroll.classifyFailure (Payroll.wrongClass true false)).toOption =
      some ⟨150000,some 153000,765000,false,false⟩ ∧
    (Payroll.classifyFailure (Payroll.wrongClass false false)).toOption =
      some ⟨300000,some 306000,765000,false,false⟩ ∧
    (Payroll.classifyFailure (Payroll.wrongClass false true)).toOption =
      (Payroll.classifyFailure (Payroll.wrongClass true false)).toOption :=
  by decide +kernel

def professionalEmployerRows (x : DefinitionLaw.Remittance) : CreditRows :=
  let a := DefinitionLaw.employerFor x
  let agency := a.any (·.onRemittanceOnly == .onlyAgencyEntrySuccessorExitPredecessor)
  let shared := a.any (·.onRemittanceOnly == .agencyLiableOtherEmployerNotExcluded)
  let credit := a.any (·.creditGoesToCustomerAndAgencyMustFurnishInformation)
  let applyCredit := fun (kind : DefinitionLaw.WageCredit) =>
    [note (credit && x.credit == kind) "Attribute potential credit to the customer"]
  let paid := DefinitionLaw.eligibleWages x
  [[note (agency || shared) "Limit payroll attribution to payments remitted by the CPEO",
    requireReview a.isNone "Determine covered fraction at each relevant site and time in the quarter"],
   [money agency x.agencyPaymentsWageTax.1,note agency "Exclusive employer for work site payments"],
   [note agency "Retain ordinary employer-type rules"],
   [note agency "Link wage bases for FICA, RRTA and FUTA"],
   [note agency "On entry CPEO succeeds customer"],
   [note agency "At termination customer succeeds CPEO"],
   [note shared "Determine CPEO liability separately"],
   [money shared x.agencyPaymentsWageTax.1, note shared "Other employer liability can coexist"],
   [note shared "Retain ordinary employer-type rules"],
   [note credit "Apply specified credit allocation"],
   [note credit "Customer may claim eligible credit"],
   [money credit paid.1,money credit paid.2],
   [money credit x.agencyPaymentsWageTax.1,money credit x.agencyPaymentsWageTax.2],
   [money credit x.customerPaidForThoseWagesAndTaxes.1,money credit x.customerPaidForThoseWagesAndTaxes.2],
   [note credit "Furnish substantiation to customer and Secretary"],
   [note (x.credit != .other) "Listed or administratively designated credit"],
   applyCredit .s41,applyCredit .s45A,applyCredit .s45B,applyCredit .s45C,applyCredit .s45R,
   applyCredit .s45AA,applyCredit .s51,applyCredit .s1396,
   [note (credit && [.s45S,.comparableDisasterRetention,.specifiedBySecretary].contains x.credit)
     "Check administrative designation of other credit"],
   [note x.relatedUnder267bOr707bSubstituting10For50 "Related customer excluded using 10% substitution"],
   [note x.remittedToSelfEmployedInThatCapacity "Exclude self-employed remuneration including partner earnings"],
   [note true "CPEO reporting and recordkeeping rules"],
   [requireReview (!x.reportedToIRS) "Report commencement or termination and customer EIN"],
   [note credit "Report information needed for customer's claim"],
   [note true "Provide specified credit and §3302 compliance information"],
   [note true "Coordinate information exchange and §7705 recordkeeping"],
   [note true "Apply CPEO regulations"]]

def motionPictureRows (x : Payroll.Picture) : CreditRows :=
  let applies := Payroll.project x
  let eligible := x.suitable168ProductionUnaffiliatedClient
  let measure := x.total3121 > 0 && x.allPaidThisWorker ≤ x.toWorkers3121 && x.toWorkers3121 ≤ x.total3121
  [[money applies (min 176100 x.allPaidThisWorker),money applies (min 7000 x.allPaidThisWorker),
    note applies "Aggregate payments by project employer for both annual wage bases only"],
   [note eligible "Covered production and independent client"],
   [note applies "Motion picture project employer"],
   [note applies "Employer or affiliates satisfy all contract and employment conditions"],
   [note x.writtenClientServicesContract "Written contract for production services"],
   [note x.unconditionalPayPromised "Unconditional obligation to remunerate workers"],
   [note x.controlsAndPaysFromOwnFunds "Controls payment and uses own accounts"],
   [note x.signatoryCBA "Signatory to labor organization agreement"],
   [note x.treatsSubstantiallyAllAsEmployees "Substantially all covered workers treated as employees"],
   [rateWhen (measure && 5*x.toWorkers3121 ≥ 4*x.total3121) 8000,
    requireReview (!measure) "Check chapter 21 annual wage totals"],
   [note eligible "Worker renders service to unaffiliated client"],
   [note eligible "§168(f)(3) property outside 18 USC §2257 record requirements"],
   [note true "Apply single-employer tests under §414(b) or (c)"]]

def moviePayroll (total : Nat) : Payroll.Picture :=
  ⟨true,true,true,true,true,true,800000,total,208000⟩

theorem professional_and_film_employer_boundaries :
    (DefinitionLaw.employerFor (DefinitionLaw.forThisEmployer 1)).map (·.creditWagesAndEmploymentTaxes) =
      some (9000,700) ∧
    (DefinitionLaw.employerFor (DefinitionLaw.forThisEmployer 0)).map (·.creditWagesAndEmploymentTaxes) =
      some (0,0) ∧ Payroll.project (moviePayroll 1000000) = true ∧
    Payroll.project (moviePayroll 1000001) = false :=
  by decide +kernel

/-- Calendar-year employer choosing Schedule H. The UI remittance
    goes directly to California. The underlying model handles one
    employee, one paid quarter and a new employer's UI rate. -/
def domesticPayrollRows (x : Payroll.HomePay) : CreditRows :=
  let valid := Payroll.validHome x
  let due := Payroll.homeTaxes x
  let file := valid && due.fileH
  let exempt := file && !x.employerWithholdingCreditOrNotExempt6654e
  [[payInCents file due.remitScheduleHCents,
    requireReview (!valid) "Verify quarter thresholds, family status, no gross-up and Schedule H eligibility"],
   [countWhen file 2025],
   [clause file False (.date ⟨2026,4,15⟩)],
   [note file "No federal employment tax deposits or §6157 installments"],
   [payInCents file due.through6654Cents,note file "Treat included amount as chapter 2 tax for §6654 only"],
   [note exempt "Exclude from the estimated tax calculation"],
   [note exempt "No §31 wage withholding credit"],
   [note exempt "Independently within §6654(e)"],
   [note (file && !exempt) "Adjust annualized installment calculation under §6654(d)(2)"],
   [note file "Domestic service employment tax"],
   [payInCents valid (due.ssAndHICents+due.additionalHeldCents),payInCents valid due.futaCents],
   [money (valid && x.federalIncomeWithheld > 0) x.federalIncomeWithheld],
   [note file "Private home includes qualifying farm domestic service"],
   [requireReview (!valid) "Determine whether other employment tax reporting displaces household procedures"],
   [note file "Coordinate assessment and collection with the employer's income return"],
   [payInCents valid due.uiAndTrainingCents,payInCents valid due.sdiCents,
     note valid "Pay California directly. Federal collection for a state requires agreement"],
   [note true "Under an agreement transfer collection to state Unemployment Trust Fund account"],
   [note true "Treat agreed collection as chapter 23 tax for administration"],
   [note true "Apply §3306(j)(1) state definition"]]

structure HouseholdEmployer where
  personal : WageHousehold
  staff : Payroll.HomePay
  scheduleHElectionAndNoDuplicatePayment : Bool
  deriving Repr, ToJson, FromJson

structure PayrollIncludingHome where
  beforeScheduleH : WageHouseholdResults
  scheduleHCents : Nat
  addedForEstimatedTaxCents : Nat
  californiaPayrollCents : Nat
  employerShareCents : Nat
  incomeReturnBalances : Int × Int
  deriving DecidableEq, Repr, ToJson

def fileWithHouseholdWorker (x : HouseholdEmployer) : Option PayrollIncludingHome := do
  guard x.scheduleHElectionAndNoDuplicatePayment
  let b ← filePayroll x.personal
  guard (b.section31Dollars.1 == 0 || x.staff.employerWithholdingCreditOrNotExempt6654e)
  let (fed,ca) ← b.applied.taxes.balanceDueLessRefund
  let home ← (Payroll.payHome x.staff).toOption
  return ⟨b,home.remitScheduleHCents,home.through6654Cents,home.sdiCents+home.uiAndTrainingCents,
    home.employerShareOnlyCents,(fed+Payroll.dollars home.remitScheduleHCents,ca)⟩

def homeEmployerJointRule (k : String) (x : HouseholdEmployer) : Option (Resolution PayrollIncludingHome) := do
  guard (k == "US:3510")
  let r ← fileWithHouseholdWorker x
  return .onlyWhen true r r

theorem homeEmployerJoint_exact (k : String) (x : HouseholdEmployer) (v : PayrollIncludingHome) :
    resolve (homeEmployerJointRule k) x = some v ↔ permits (homeEmployerJointRule k) x v :=
  prescribed_effect _ _ _

def employsAtHome (salary : Nat) : HouseholdEmployer :=
  ⟨marriedAbove200,Payroll.hire salary,true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem household_worker_annual_threshold :
    (fileWithHouseholdWorker (employsAtHome 2799)).map (·.scheduleHCents) = some 5038 ∧
    (fileWithHouseholdWorker (employsAtHome 2800)).map
      (fun y => (y.scheduleHCents,y.addedForEstimatedTaxCents,y.californiaPayrollCents)) =
        some (47880,47880,13160) :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
