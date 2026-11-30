import TaxLaw.EmployerAllocation
import TaxLaw.WageAuthority
import TaxLaw.AgentLiability
import TaxLaw.EmployerRecords

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for Payroll.PublicService, Payroll.Officer, Payroll.Deducted
deriving instance Repr, ToJson, FromJson for Payroll.Application, Payroll.TaxPair, Payroll.Correction

def publicFiledBy (x : Payroll.PublicService) :=
  match Payroll.authority x with
  | .headOrDesignee => "Agency or instrumentality head controlling the service or designee"
  | .headOfTransferringAgency => "Head of the transferring federal agency"
  | .departmentSecretaryOrDesignee => "Secretary of the department operating the Coast Guard or designee"
  | .governorOrDesignee => "Territorial governor or designee"
  | .mayorOrDesignee => "Mayor of the District of Columbia or designee"

def sectCoverage (x : Payroll.TaxPair) : CreditRows :=
  let worker := Payroll.current x.quarter x.worker
  let employer := !x.employerOrEveryPartner.isEmpty && x.employerOrEveryPartner.all (Payroll.current x.quarter)
  let allApps := x.worker :: x.employerOrEveryPartner
  let approved := allApps.all (·.approvedWithEvidenceWaiverFindingsAndNoBenefits)
  let start := allApps.foldl (fun a v => max a v.firstWholeQualifyingAfter) 0
  let expiry := allApps.filterMap (·.firstFailureOfQualificationOrSectFinding)
  [[countWhen true x.quarter],
   [countWhen employer x.employerOrEveryPartner.length,note employer "Employer or each partner qualifies"],
   [note worker "Employee has current approved application"],
   [note (Payroll.bothRespected x) "Wages paid by this employer exempt from §§3101 and 3111"],
   [note approved "Approval required for each application"],
   [note approved "Evidence of beliefs and waiver under §1402(g)"],
   [note approved "Commissioner's sect findings"],
   [note approved "No listed benefits payable, including those blocked only by §203"],
   [note (Payroll.bothRespected x) "Quarter falls in common effective period"],
   [countWhen approved start,note approved "First full qualifying quarter after each filing"],
   [countWhen (!expiry.isEmpty) (expiry.foldl min (expiry.headD 0)),
    note (!expiry.isEmpty) "First excluded quarter of individual or sect failure"]]

def sectExample (q : Nat) : Payroll.TaxPair :=
  ⟨⟨true,0,1,none⟩,[⟨true,1,2,some 4⟩,⟨true,0,1,none⟩],q⟩

theorem sect_period_shared_by_partners :
    Payroll.bothRespected (sectExample 1) = false ∧ Payroll.bothRespected (sectExample 2) = true ∧
    Payroll.bothRespected (sectExample 3) = true ∧ Payroll.bothRespected (sectExample 4) = false :=
  by decide +kernel

def stateReturnAuthority (x : Payroll.PublicService) : CreditRows :=
  let oversight := fun kind =>
    [note (x == kind) (publicFiledBy x),
     note (x == kind) "§3111 remittance may disregard annual base for administrative convenience"]
  [[note (x == .stateMedicare) "Medicare taxes for covered state or subdivision service"] ++
     oversight .stateMedicare,oversight .guam,oversight .americanSamoa,oversight .district]

def correctionRows (x : Payroll.Correction) (unit : Option Payroll.PublicService) : CreditRows :=
  let applies := [3101,3111,3201,3221,3402].contains x.sectionNo && x.paid < x.due
  let adjust := applies && x.allowedUnderRegulations
  let separate := fun (test : Payroll.PublicService → Bool) =>
    [note (applies && unit.any test) "Each authorized return maker is a separate employer for adjustment"]
  [[money adjust (x.due-x.paid),note adjust "Adjust payment and withholding without interest as prescribed"],
   separate (fun p => p == .controllingFederal || p == .coastGuardFacility),
   separate (fun p => p == .guam || p == .americanSamoa),separate (· == .district),
   separate (· == .stateMedicare),
   [money (applies && !adjust) (x.due-x.paid),note (applies && !adjust) "Assess and collect unadjustable shortfall"]]

inductive EmployerObligation where
  | employerExemption (federalInstrumentality specificallyExempt3111 : Bool)
  | federalOffice (authority : Payroll.PublicService)
  | deemedFicaPayment (tax : Payroll.Deducted)
  | foreignServiceEstimate (lastYear : Nat)
  | stateOffice (authority : Payroll.PublicService)
  | stateFicaReturn (officer : Payroll.Officer)
  | bothSectExempt (applications : Payroll.TaxPair)
  | chapterName (chapterNo : Nat)
  | wageKind (q : WithholdingWages)
  | payable (tax : Withheld.Agent)
  | publicReturn (officer : Payroll.Officer)
  | collected (noncashFringe : Bool)
  | nondeductibleTax (levy amount : Nat) (employerExpense : Bool)
  | paidWrongChapter (paidUnder amount properTax : Nat) (noLiabilityForPeriod : Bool)
  | delegatedAgent (agent : Payroll.Agent)
  | placement (q : Payroll.Referral)
  | sales (q : Payroll.SaleContract)
  | failureToWithhold (q : Payroll.Reclassify)
  | domesticService (x : Payroll.HomePay)
  | certifiedEmployer (x : DefinitionLaw.Remittance)
  | production (x : Payroll.Picture)
  | wageAdjustment (q : Payroll.Correction) (authority : Option Payroll.PublicService)
  | withholdingRefund (chapterNo overpaid heldPartOfOverpayment : Nat)
  deriving Repr, ToJson, FromJson

def employerPlan : EmployerObligation → Plan CreditEffect
  | .employerExemption applies named =>
      ⟨"US:3112",[[note (applies && Payroll.instrumentality named) "Apply specific exemption",
        note (applies && !named) "General immunity alone leaves §3111 tax applicable"]]⟩
  | .federalOffice p =>
      let us := Payroll.federalService p
      ⟨"US:3122",[[note us (publicFiledBy p),note us "Determine remuneration, file and pay subject to Treasury wage and employment determinations",
        note us "May pay §3111 above annual base without seeking refund",
        note (p == .controllingFederal) "Use uniformed-service pay appropriations for covered military pay. Secretary of Defense heads specified civilian exchanges"]]⟩
  | .deemedFicaPayment p =>
      let paid := p.statuteRequiresOrPermits && p.payableToFederalStateOrSubdivision
      ⟨"US:3123",[[money (paid && p.on.valid) p.amount,clause paid (!p.on.valid) (.date p.on),
        requireReview (paid && !p.on.valid) "Check date of payroll deduction"]]⟩
  | .foreignServiceEstimate last =>
      ⟨"US:3124",[[countWhen true (last+3),note true "Latest next estimate of §3121(b)(9) reduction for annual report"]]⟩
  | .stateOffice x => ⟨"US:3125",stateReturnAuthority x⟩
  | .stateFicaReturn x =>
      ⟨"US:3126",[[note (Payroll.mayFile x) "Authorized state officer or employee may file both FICA amounts"]]⟩
  | .bothSectExempt q => ⟨"US:3127",sectCoverage q⟩
  | .chapterName n => ⟨"US:3128",[[note (n == 21) "Federal Insurance Contributions Act"]]⟩
  | .wageKind q => ⟨"US:3401",chapter24WageRows q⟩
  | .payable x =>
      ⟨"US:3403",[[money true x.required,money true (Withheld.outstanding x),
        money true x.otherwiseImposedPenaltyAndInterest,
        note true "Required principal, remaining principal after §3402(d), other charges. Employer protected for payment"]]⟩
  | .publicReturn x =>
      ⟨"US:3404",[[note (Payroll.mayFile x) "Authorized public officer or employee may file chapter 24 return"]]⟩
  | .collected fringe =>
      ⟨"US:3501",[[note true "Secretary collects into Treasury internal revenue receipts"],
        [note fringe "Employer collects or pays on prescribed noncash fringe schedule"]]⟩
  | .nondeductibleTax n amount employer =>
      ⟨"US:3502",[[money (!employer && [3101,3201,3211].contains n) amount,
        note (!employer && [3101,3201,3211].contains n) "Disallow employee or representative tax deduction"],
        [money (n == 24) amount,note (n == 24) "Chapter 24 withheld tax nondeductible for payer and payee"]]⟩
  | .paidWrongChapter n amount due noTax =>
      let ok := [21,22].contains n && noTax
      let (credit,refund) := Payroll.reverseCredit amount due
      ⟨"US:3503",[[money ok credit,money ok refund,note ok "Credit other chapter for this taxpayer and refund remainder"]]⟩
  | .delegatedAgent a =>
      let designated := a.wageControlCustodyOrPays && a.designatedForThisAct
      ⟨"US:3504",[[note designated "Agent performs designated employer functions",
        note (designated && a.regulationsAssumePenalty) "Employer penalties also apply to agent",
        note (!designated || !a.originalReleasedByRegulation) "Original employer liable"]]⟩
  | .placement q =>
      ⟨"US:3506",[[note (Payroll.agencyOnly q) "Neither employer nor employee relationship to placement service"],
        [note q.childAgedOrDisabledCare "Personal attendance, companionship or household care"],
        [note true "Apply placement-service regulations"]]⟩
  | .sales x => ⟨"US:3508",sellerTreatment x⟩
  | .failureToWithhold x => ⟨"US:3509",reclassifiedWorkerRows x⟩
  | .domesticService x => ⟨"US:3510",domesticPayrollRows x⟩
  | .certifiedEmployer x => ⟨"US:3511",professionalEmployerRows x⟩
  | .production x => ⟨"US:3512",motionPictureRows x⟩
  | .wageAdjustment u p => ⟨"US:6205",correctionRows u p⟩
  | .withholdingRefund n paid held =>
      let ok := [3,4,24].contains n && held ≤ paid
      ⟨"US:6414",[[money ok (paid-held),note ok "Employer or agent recovery excludes amounts deducted from recipients",
        requireReview (held > paid) "Identify withheld portion of excess remittance"]]⟩

def shortPayroll (paidByWorker : Bool) : Withheld.Agent :=
  ⟨1000,400,200,40000,5400,paidByWorker,44⟩

theorem employer_obligation_after_payment :
    Withheld.outstanding (shortPayroll false) = 800 ∧ Withheld.outstanding (shortPayroll true) = 200 ∧
    (shortPayroll true).otherwiseImposedPenaltyAndInterest = 44 ∧
    Payroll.reverseCredit 4075 3400 = (3400,675) :=
  by decide +kernel

abbrev employerWagesRule := readPlan employerPlan

theorem employerWages_cases (k : String) (x : EmployerObligation) (v : Judgments CreditEffect) :
    resolve (employerWagesRule k) x = some v ↔ permits (employerWagesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
