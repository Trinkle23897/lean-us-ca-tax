import TaxLaw.CashWithoutClaimedOwner
import TaxLaw.DeficiencySuspensions
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open California.Statute (plusDays)

inductive DemandRecipient where
  | taxpayer | transferees | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure IncomeDemand where
  today : Date
  periodStart : Date
  periodEnd : Date
  findingOn : Date
  ftbFindsAssessmentAtRiskFromDelay : Bool
  ftbFindsCollectionAtRiskFromDelay : Bool
  unclaimedCash : Option UnclaimedCash
  terminationDeclared : Bool
  issuedWithFindingsOn : Option Date
  recipient : DemandRecipient
  jeopardizedTaxOrDeficiencyCents : Nat
  interestPenaltiesAdditionsCents : Nat
  previouslyNoticed19033 : List (Date × Nat)
  articleAssessmentOn : Option Date
  assessmentPersonallyApprovedInWritingByChiefCounselOrDelegate : Bool
  levyOn : Option Date
  levyPersonallyApprovedInWritingByChiefCounselOrDelegate : Bool
  ordinaryShortPeriodNetCents : Int
  otherAccruedIncomeCents : Nat
  otherIncurredDeductionsCents : Nat
  paymentEnforcementProceeding : Bool
  ftbNoticeCertificate : Bool
  deriving Repr, ToJson, FromJson
def cashGround (q : IncomeDemand) :=
  q.unclaimedCash.any (fun c => presumeGrossAndJeopardy c && c.possession.stamp ≤ q.findingOn.stamp &&
    q.periodStart.stamp ≤ c.possession.stamp && c.possession.stamp ≤ q.periodEnd.stamp)
def findsJeopardy (q : IncomeDemand) :=
  q.periodStart.valid && q.periodEnd.valid && q.findingOn.valid && q.today.valid &&
   q.periodStart.stamp ≤ q.periodEnd.stamp && q.periodStart.stamp ≤ q.findingOn.stamp &&
   q.findingOn.stamp ≤ q.today.stamp &&
   (q.ftbFindsAssessmentAtRiskFromDelay || q.ftbFindsCollectionAtRiskFromDelay || cashGround q)
def canTerminate (q : IncomeDemand) := findsJeopardy q && q.findingOn.stamp ≤ q.periodEnd.stamp
def shortPeriodIncome (q : IncomeDemand) :=
   q.ordinaryShortPeriodNetCents + (q.otherAccruedIncomeCents : Int) - (q.otherIncurredDeductionsCents : Int)
def jeopardyTotal (q : IncomeDemand) := q.jeopardizedTaxOrDeficiencyCents+q.interestPenaltiesAdditionsCents
def notifiedOfJeopardy (q : IncomeDemand) : Option Date := do
  guard (findsJeopardy q && q.recipient != .other &&
         (!q.terminationDeclared || (canTerminate q && q.recipient == .taxpayer)))
  let d ← q.issuedWithFindingsOn
  guard (d.valid && q.findingOn.stamp ≤ d.stamp && d.stamp ≤ q.today.stamp)
  return d
def postAmendmentAction (q : IncomeDemand) (d : Date) :=
  d.valid && d.stamp > 19991010 && q.findingOn.stamp ≤ d.stamp && d.stamp ≤ q.today.stamp
-- FTB 4058C confirms personal approval is needed for an assessment.
-- The thirty-day qualification concerns levy.
def authorizedJeopardyAssessment (q : IncomeDemand) :=
  findsJeopardy q && (!q.terminationDeclared || canTerminate q) &&
    q.articleAssessmentOn.any (postAmendmentAction q) &&
    q.assessmentPersonallyApprovedInWritingByChiefCounselOrDelegate
def approvedOrMatureLevy (q : IncomeDemand) :=
  q.levyOn.any fun levy => postAmendmentAction q levy && (notifiedOfJeopardy q).any (fun notice =>
    notice.stamp ≤ levy.stamp && (q.levyPersonallyApprovedInWritingByChiefCounselOrDelegate ||
       (plusDays 30 notice).stamp ≤ levy.stamp))
def doublesAsNpa (q : IncomeDemand) :=
  let endDay := if q.terminationDeclared then q.findingOn else q.periodEnd
  authorizedJeopardyAssessment q && !q.previouslyNoticed19033.contains (endDay,jeopardyTotal q)
def jeopardyDemandRows (src : String) (q : IncomeDemand) : Plan RegionalEffect :=
  let current := canTerminate q
  let found := findsJeopardy q
  let cut := current && q.terminationDeclared
  let valid := (notifiedOfJeopardy q).isSome
  let proof := q.paymentEnforcementProceeding
  let row :=
    if src == "19081" then
      [clause found False (.instruction "For a current or past year, FTB may mail or issue findings and demand the amount at risk, interest, penalties and additions immediately from the taxpayer or transferees."),
       clause found False (.cents (jeopardyTotal q)),
       clause (doublesAsNpa q) False (.instruction "Treat the Article 5 assessment also as issued under §19033 for this amount and taxable year.")]
    else if src == "19082" then
      [clause current False (.instruction "FTB may terminate this current taxable period immediately."),
       clause cut False (.instruction "Issue or mail the declaration and findings to the taxpayer and demand a return and immediate payment. Include accrued income and incurred deductions through termination if not already included."),
       clause cut False (.deadline q.findingOn),
       clause cut False (.cents (shortPeriodIncome q)),
       clause (cut && valid) False (.instruction "Tax for the terminated period is due now, regardless of the ordinary return or payment date."),
       clause (cut && valid) False (.cents q.jeopardizedTaxOrDeficiencyCents)]
    else
      [clause (proof && found && !q.terminationDeclared) False
         (.instruction "A §19081 finding is presumptive evidence of jeopardy, whether or not made after notice."),
       clause (proof && q.ftbNoticeCertificate) False
          (.instruction "FTB's certificate is presumptive evidence of mailing or issuance of the statutory notices.")]
  ⟨src,[row]⟩
def collectionThreat : IncomeDemand :=
  ⟨⟨2026,12,15⟩,⟨2025,1,1⟩,⟨2025,12,31⟩,⟨2025,6,30⟩,false,true,none,false,
    some ⟨2025,6,30⟩,.taxpayer,130000,7000,[],some ⟨2025,6,30⟩,true,
    some ⟨2025,7,30⟩,false,2400000,70000,20000,true,true⟩
theorem early_levy_and_duplicate_notice :
    let q := collectionThreat
    approvedOrMatureLevy q ∧ ¬approvedOrMatureLevy {q with levyOn := some ⟨2025,7,29⟩} ∧
    doublesAsNpa q ∧ ¬doublesAsNpa {q with previouslyNoticed19033 := [(q.periodEnd,137000)]} ∧
    ¬authorizedJeopardyAssessment {q with assessmentPersonallyApprovedInWritingByChiefCounselOrDelegate := false} ∧
    shortPeriodIncome {q with terminationDeclared := true} = 2450000 ∧
    ¬canTerminate {q with findingOn := ⟨2026,1,1⟩} := by decide +kernel
end TaxLaw.StateProcedureLaw
