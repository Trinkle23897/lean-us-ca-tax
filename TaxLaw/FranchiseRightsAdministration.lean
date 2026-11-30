import TaxLaw.FranchiseAdvocateDecision
import TaxLaw.TaxDelivery

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def directRow (b : Bool) (text : String) : List (Norm Effect) :=
  [clause b False (.instruction text)]

def actName (src : String) (_ : Unit) : Plan Effect :=
  ⟨src,[directRow true "This part may be cited as the Katz-Harris Taxpayers’ Bill of Rights Act."]⟩
structure RightsContext where
  assessmentOrCollection : Bool
  publicEducationOrLegalClarity : Bool
  ftbProceedingWithTaxpayer : Bool
  informationRelevantToLiability : Bool
  deriving Repr, ToJson, FromJson
def purposeRows (src : String) (p : RightsContext) : Plan Effect :=
  ⟨src,[
    directRow p.assessmentOrCollection "Legislative intent protects taxpayers' rights, privacy and property from oppression.",
    directRow p.publicEducationOrLegalClarity "Promote informed self-assessment and better taxpayer-government relations.",
    [clause p.ftbProceedingWithTaxpayer False (.instruction "Seek the correct liability."),
     clause (p.ftbProceedingWithTaxpayer ∧ p.informationRelevantToLiability) False
      (.instruction "FTB may inquire and shall allow every opportunity to present that information.")]]⟩

def applicableTitle (src : String) (yearAndSpecialRule : Nat × Bool) : Plan Effect :=
  let date := California.Construction.specifiedDate yearAndSpecialRule.1
  ⟨src,[[clause date.isSome yearAndSpecialRule.2 (.instruction
           ("IRC, IRC of 1954 and IRC of 1986 refer to Title 26 as amended through " ++
            toString ((date.map Date.stamp).getD 0) ++ ".")),
          clause date.isNone yearAndSpecialRule.2 (.review "Verify §17024.5(a)(1) for this taxable year.")]]⟩
def employeeReference (src : String) (individualAndException : Bool × Bool) : Plan Effect :=
  ⟨src,[[clause individualAndException.1 individualAndException.2
      (.instruction "For employee status use Labor Code Division 3, Chapter 2, Article 1.5 beginning at §2775.")]]⟩

inductive ReportItem where
  | provision | amount | industry | years | assistance | filings
  | legalChanges | training | communications | enforcement
  | summary | nature | correctiveSteps
  deriving Repr, DecidableEq, ToJson, FromJson
structure AnnualPackage where
  reportYear : Nat
  sentToLegislature : Option Date
  compiledAndAnalyzedSample : Bool
  hearings : List Hearing
  contents : List ReportItem
  deriving Repr, ToJson, FromJson
def includesAll (p : AnnualPackage) (items : List ReportItem) :=
  items.all p.contents.contains
def auditFields : List ReportItem := [.provision,.amount,.industry,.years,.assistance,.filings]
def recommendations : List ReportItem := [.legalChanges,.training,.communications,.enforcement]
def grantedDetails : List ReportItem := [.summary,.nature,.correctiveSteps]
def completeSample (p : AnnualPackage) := p.compiledAndAnalyzedSample && includesAll p auditFields
def timelyReport (p : AnnualPackage) :=
  p.sentToLegislature.any (fun d => d.valid && d.stamp ≤ (Date.mk p.reportYear 1 15).stamp)
def completeInquiry (p : AnnualPackage) :=
  completeSample p && hearingsNeeded 1 true p.hearings == 0
def annualPackageRows (src : String) (p : AnnualPackage) : Plan Effect :=
  let need (field : ReportItem) := directRow (!p.contents.contains field)
  ⟨src,[
    [clause True False (.instruction "Identify recurrent noncompliance systematically each year and report findings to the Legislature."),
     clause True False (.deadline ⟨p.reportYear,1,15⟩),
     clause (timelyReport p) False (.instruction "The annual report was submitted by its nominal deadline.")],
    directRow (!completeInquiry p) "Complete both required inquiries.",
    directRow (!completeSample p) "Compile and analyze audit samples containing at least all six fields.",
    need .provision "Include violated statutes or regulations.",
    need .amount "Include the tax involved.",
    need .industry "Include taxpayer industry or business.",
    need .years "Include the number of years audited.",
    need .assistance "Include whether professional return preparation was used.",
    need .filings "Include whether income tax or bank and corporation tax returns were filed.",
    directRow (hearingsNeeded 1 true p.hearings > 0)
      "Hold an annual hearing before the board itself for industry and individual proposals on personal income or corporation taxes.",
    directRow (!includesAll p recommendations) "Complete recommendations for compliance and uniform administration.",
    need .legalChanges "Recommend changes in statute or regulation.",
    need .training "Recommend improvements in staff training.",
    need .communications "Recommend improvements in taxpayer communications and education.",
    need .enforcement "Recommend stronger enforcement capabilities.",
    directRow (!includesAll p grantedDetails)
       "Summarize §21004(c) relief cases, the nature of each error or delay and steps taken to remedy systemic causes."]⟩
theorem annual_report_requires_hearing (p : AnnualPackage) :
    completeInquiry {p with hearings := []} = false := by
  simp [completeInquiry,hearingsNeeded]

structure WaiverCandidate where
  actualOrPossibleAssessment : Date
  statutoryAuthority : String
  stateBestInterestsJeopardized : Bool
  willfulNeglect : Bool
  intendedNoncompliance : Bool
  deriving Repr, ToJson, FromJson
def limitedWaiver (src : String) (p : WaiverCandidate) : Plan Effect :=
  let covered := p.actualOrPossibleAssessment.valid && p.actualOrPossibleAssessment.year ≥ 1995
  ⟨src,[
   [clause (covered && ["19011","19141.5(a)"].contains p.statutoryAuthority)
        (p.stateBestInterestsJeopardized || p.willfulNeglect || p.intendedNoncompliance)
       (.instruction "On individual determination FTB may refrain from imposing, or waive, the penalty.")],
   directRow covered "Penalty within the assessment or imposition date window."]⟩

structure SeparatedFilers where
  request : Date
  writtenByEitherFiler : Bool
  dueOnJointReturnCents : Nat
  stillMarried : Bool
  stillInSameHousehold : Bool
  deriving Repr, ToJson, FromJson
def filerDisclosure (q : SeparatedFilers) :=
  q.request.valid && q.request.year ≥ 1998 && q.writtenByEitherFiler &&
    q.dueOnJointReturnCents > 0 && (!q.stillMarried || !q.stillInSameHousehold)
def jointCollectionRows (src : String) (q : SeparatedFilers) : Plan Effect :=
  ⟨src,[directRow (filerDisclosure q)
     "Notwithstanding confidentiality under §19542 ff., tell the requesting filer in writing about attempts against the other, their general nature and amounts collected.",
    directRow (q.request.valid && q.request.year ≥ 1998) "Within the statutory request period."]⟩
theorem separation_suffices :
    filerDisclosure ⟨⟨1998,1,1⟩,true,1,true,false⟩ ∧
    filerDisclosure ⟨⟨1998,1,1⟩,true,1,true,true⟩ = false := by decide +kernel

structure DataDispute where
  appeal : Date
  appealSection : Nat
  reasonableDispute : Bool
  thirdPartyIncomeReturnSection : Option Nat
  eddFurnishedWages : Bool
  access1088gOr13050e : Bool
  accessUnderExchangeAgreement : Bool
  timelyAccessToRequestedWitnessesInformationDocuments : Bool
  otherwiseFullyCooperated : Bool
  deriving Repr, ToJson, FromJson
def thirdPartyItem (d : DataDispute) :=
  d.thirdPartyIncomeReturnSection.any (fun n => 18637 ≤ n && n ≤ 18647)
def eddItem (d : DataDispute) :=
  d.eddFurnishedWages && (d.access1088gOr13050e || d.accessUnderExchangeAgreement)
def cooperated (d : DataDispute) :=
  d.timelyAccessToRequestedWitnessesInformationDocuments && d.otherwiseFullyCooperated
def ftbMustProduce (d : DataDispute) :=
  d.appeal.valid && d.appeal.year ≥ 1998 && [19045,19324].contains d.appealSection &&
    d.reasonableDispute && (thirdPartyItem d || eddItem d) && cooperated d
def evidenceRows (src : String) (d : DataDispute) : Plan Effect :=
  ⟨src,[directRow (ftbMustProduce d) "FTB must produce additional reasonable and probative information on the assessment.",
    directRow (d.reasonableDispute && (thirdPartyItem d || eddItem d)) "Reasonably disputed information within this section.",
    directRow (thirdPartyItem d) "Covered third-party income information return.",
    directRow (eddItem d) "Covered EDD wage information accessible to the FTB.",
    directRow (cooperated d) "Fully cooperated, including timely inspection of reasonably requested evidence within taxpayer control."]⟩
theorem no_access_fails_burden (d : DataDispute) :
    ftbMustProduce {d with timelyAccessToRequestedWitnessesInformationDocuments := false} = false := by
  simp [ftbMustProduce,cooperated]

def matchPayment (src : String) (receivedAndIdentified : Date × Bool) : Plan Effect :=
  let (d,identified) := receivedAndIdentified
  let tryNotify := d.valid && d.year ≥ 1998 && !identified
  ⟨src,[[clause tryNotify False (.instruction "Make reasonable efforts to notify the payer of inability to associate payment."),
         clause tryNotify False (.deadline (California.Statute.plusDays 60 d))]]⟩

structure DelinquencyMail where
  taxYearBegins : Date
  delinquentAccount : Bool
  delinquencyAsOfNoticeCents : Nat
  priorNoticeReturnedFromRecordAddress : Bool
  dischargedUnderGovernmentCode12433ff : Bool
  deriving Repr, ToJson, FromJson
def annualNoticeRows (src : String) (p : DelinquencyMail) : Plan Effect :=
  let covered := p.taxYearBegins.valid && p.taxYearBegins.year ≥ 1998 && p.delinquentAccount
  let excepted := p.priorNoticeReturnedFromRecordAddress || p.dischargedUnderGovernmentCode12433ff
  ⟨src,[[clause covered excepted (.instruction "At least annually mail written notice of delinquency as of notice date."),
         clause covered excepted (.cents p.delinquencyAsOfNoticeCents)],
         directRow (covered && excepted) "Account excepted from annual mailing."]⟩

structure PrivateDelivery where
  filingPart : String
  mailingUnderRelatedLaw : Bool
  government11003 : Bool
  tradeOrBusiness : Bool
  serviceDesignated7502f : Bool
  electronicRecordInRegularCourse : Option Date
  coverMarkedDateGivenToCarrier : Option Date
  electronicFiling : Bool
  deriving Repr, ToJson, FromJson
def designatedService (d : PrivateDelivery) := d.tradeOrBusiness && d.serviceDesignated7502f
def coveredMailPart (d : PrivateDelivery) := ["10","10.2","10.7","11","21001ff"].contains d.filingPart
def privateDate (d : PrivateDelivery) : Option Date := do
  guard ((coveredMailPart d || d.mailingUnderRelatedLaw) && designatedService d)
  let a := d.electronicRecordInRegularCourse
  let b := d.coverMarkedDateGivenToCarrier
  guard (a.all Date.valid && b.all Date.valid && (a.isNone || b.isNone || a == b))
  a <|> b
def privateDeliveryRows (src : String) (d : PrivateDelivery) : Plan Effect :=
  let applicable := (coveredMailPart d || d.mailingUnderRelatedLaw) && designatedService d
  let day := privateDate d
  ⟨src,[[clause applicable False (.instruction "Treat the service as US mail under Government Code §11003."),
         clause day.isSome False (.instruction ("Cancellation mark date " ++ toString ((day.map Date.stamp).getD 0))),
         clause (applicable && day.isNone) False (.review "Verify the regular business electronic record or marked cover and resolve conflicting dates.")],
    directRow (designatedService d) "Treasury-designated trade or business service under IRC §7502(f) as amended by PL 104-168.",
    directRow ((coveredMailPart d || d.government11003) && d.electronicFiling)
      "Use §7502(c)(2) regulations as revised by TD 8932 for electronic proof of delivery and postmark date."]⟩
theorem no_substitution_for_undesignated_service (d : PrivateDelivery) :
    privateDate {d with serviceDesignated7502f := false} = none := by
  simp [privateDate,designatedService,guard]

end TaxLaw.StateProcedureLaw
