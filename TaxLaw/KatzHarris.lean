import TaxLaw.TransportRevenues
import TaxLaw.FederalCutoff
namespace TaxLaw.TraderRights
open Procedure SourceReading Merchants Lean
def incomeRights : Article "CA:21001" :=
  ⟨onFacts (fun _ : Unit => "Katz-Harris Taxpayers' Bill of Rights Act")⟩
def incomePurpose : Article "CA:21002" := ⟨purpose.rule⟩
def incomeBoard : Article "CA:21003" :=
  ⟨onFacts (fun contraryContext : Bool => ("Franchise Tax Board", if contraryContext then none else some [10,11]))⟩
def federalVersion : Article "CA:21003.1" :=
  ⟨direct (fun yearExplicit : Nat × Bool => !yearExplicit.2)
     (fun q => California.Construction.specifiedDate q.1)⟩
inductive Origin where
  | filingOrPaymentProcessingError | unreasonableBoardDelay | erroneousWritingOutside21012 | other
  deriving DecidableEq
structure Advocate where
  stay : Stay
  year : Nat
  source : Origin
  significantTaxpayerFault : Bool
  otherReliefAvailable : Bool
  additionsAttributable : Nat
  indexedYearlyMaximumCents : Nat
  sameYearAlreadyGrantedCents : Nat
def additional (x : Advocate) :=
  if x.year ≥ 2016 && x.source != .other && !x.significantTaxpayerFault && !x.otherReliefAvailable then
    min x.additionsAttributable
      ((if x.year == 2016 then 1000000 else x.indexedYearlyMaximumCents)-x.sameYearAlreadyGrantedCents)
  else 0
def ftbAdvocate : Article "CA:21004" :=
  ⟨onFacts (fun q => (stayed q.stay,additional q,decide (additional q > 50000),
    "Highest priority for irreparable loss. Coordinate with Chief Counsel, concurrence above $500, notify board and retain record at least a year."))⟩
def ftbEducation : Article "CA:21005" :=
  ⟨onFacts (fun q : Education =>
     (q.groupInReport || q.auditOrCompliance,"Include at least these groups. Consult advocate and address confusing provisions."))⟩
def incomeAnnual : Article "CA:21006" :=
  ⟨onFacts (fun year : Nat => ((⟨year,1,15⟩ : Date),
     "Legislative report on recurrent noncompliance, sample analysis, hearing, recommendations and §21004(c) relief"))⟩
def clarity : Article "CA:21007" :=
  ⟨onFacts (fun appropriateNotice_booklet : Bool × Bool =>
    (appropriateNotice_booklet.1 || appropriateNotice_booklet.2,appropriateNotice_booklet.2,
      "Plain procedural and rights statement. Booklet also alerts filers to possible federal audit record requests."))⟩
def incomeQuota : Article "CA:21008" :=
  ⟨onFacts (fun performanceOrProductionUsingRevenue : Bool =>
    (performanceOrProductionUsingRevenue,"Prohibited. Annual compliance letter to Legislature."))⟩
def contact : Article "CA:21009" :=
  ⟨onFacts (fun evaluatesContactAndReportsAnnually : Bool × Bool =>
    evaluatesContactAndReportsAnnually.1 && evaluatesContactAndReportsAnnually.2)⟩
def incomeDelay : Article "CA:21010" :=
  ⟨onFacts (fun elapsed_standard : Nat × Nat =>
    ("Cooperative plan by July 1 1989 for amended claims, protests and appeals. Review overdue.",
      decide (elapsed_standard.1 > elapsed_standard.2)))⟩
def incomeProtest : Article "CA:21011" :=
  ⟨onFacts (fun hearingAndImpossibleButReasonable : Hearing × Bool =>
    let (x,b) := hearingAndImpossibleButReasonable
    (x.convenientBoardOfficeReasonableTime || b) && x.informedBeforeOfRightToAdvisor &&
      (!x.recorded || x.priorNoticeOfRecording && x.taxpayerEntitledToCopy))⟩
def incomeDiscipline : Article "CA:21014" :=
  ⟨direct (fun conductFppc : Conduct × Bool =>
    let (q,fppc) := conductFppc
    q.knowingOfficialNontaxInquiryOrSurveillance && !q.otherwiseLawfulOrganizedCrimeInquiry &&
      !q.multipleViolationInformationExchangeIncludingTax && !fppc)
      (fun _ => "Civil Service Act discipline including dismissal")⟩
def discretionaryPenalty : Article "CA:21015" :=
  ⟨direct (fun x : Nat × String × Bool × Bool =>
    let (y,provision,endangered,willfulOrIntent) := x
    y ≥ 1995 && ["19011","19141.5(a)"].contains provision && !endangered && !willfulOrIntent)
     (fun _ => "May refrain or waive case by case")⟩
end TaxLaw.TraderRights
