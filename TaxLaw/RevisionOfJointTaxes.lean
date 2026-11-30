import TaxLaw.RegionalAgencyRights
import TaxLaw.AdministrativeRefundAppeals
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

-- One spouse and year. Split gross items into disjoint portions by
-- actual earnings or management and control, ignoring community rules.
structure SpouseIncomeItem where
  grossCents : Nat
  earnedByApplicant : Bool
  managedAndControlledByApplicant : Bool
  communityIncome : Bool
  taxableToApplicant : Bool
  directedReceivedOrSpentByApplicant : Bool
  part10TaxOnItemCents : Nat
  deriving Repr, ToJson, FromJson
inductive DissolutionForum where
  | dissolutionOfMarriage | terminationOfRegisteredDomesticPartnership | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure SpouseTaxOrder where
  forum : DissolutionForum
  orderDated : Date
  eachYearSeparatelyStated : Bool
  ratioNumerator : Nat
  ratioDenominator : Nat
  servedFTB : Option Date
  receivedAndAcknowledged : Option Date
  certificateObtainedAndFiledInCourt : Bool
  deriving Repr, ToJson, FromJson
structure SpouseTaxRequest where
  knowsOfNonpaymentAtFiling : Bool
  prudentPersonWouldKnowAtFiling : Bool
  absenceOfKnowledgeAndReasonEstablished : Bool
  inequitableUnderAllCircumstances : Bool
  otherSpouseNotified : Option Date
  determinationOn : Option Date
  granted : Bool
  actionMailedToBothOn : Option Date
  appealsByEitherSpouseUnder19045 : List Date
  yearClosedByLimitationsResJudicataOrOtherwise : Bool
  deriving Repr, ToJson, FromJson
structure JointTaxAccount where
  asOf : Date
  jointReturnBySpouses : Bool
  income : List SpouseIncomeItem
  taxDueCents : Nat
  penaltiesAndInterestDueCents : Nat
  -- Count payments made before the effective date of the route
  -- under review. Run separately if the balances differ by route.
  alreadyPaidCents : Nat
  availableOtherYearCreditCents : Nat
  order : Option SpouseTaxOrder
  request : Option SpouseTaxRequest
  closures : Option (List Date)
  deriving Repr, ToJson, FromJson
def liableForCommunityIncome (i : SpouseIncomeItem) :=
  i.communityIncome && (i.taxableToApplicant || i.directedReceivedOrSpentByApplicant)
def attributedToSpouse (i : SpouseIncomeItem) := i.earnedByApplicant || i.managedAndControlledByApplicant
def spouseIncome (q : JointTaxAccount) := ((q.income.filter attributedToSpouse).map (·.grossCents)).sum
def reportableIncome (q : JointTaxAccount) := (q.income.map (·.grossCents)).sum
def annualJointDebt (q : JointTaxAccount) := q.taxDueCents + q.penaltiesAndInterestDueCents
def paidBeforeRelief (agency : Bool) (q : JointTaxAccount) :=
  min (annualJointDebt q) (q.alreadyPaidCents + if agency then q.availableOtherYearCreditCents else 0)
def allocatedDebt (q : JointTaxAccount) : Rat :=
  ((annualJointDebt q * spouseIncome q : Nat) : Rat) / (reportableIncome q : Rat)
def spouseMinimum (agency : Bool) (q : JointTaxAccount) :=
  max (allocatedDebt q) (paidBeforeRelief agency q : Rat)
def spouseReduction (agency : Bool) (q : JointTaxAccount) :=
  (annualJointDebt q : Rat) - spouseMinimum agency q
def unpaidJointDebt (agency : Bool) (q : JointTaxAccount) :=
  q.asOf.valid && q.jointReturnBySpouses && paidBeforeRelief agency q < annualJointDebt q
def requiresCertificate (q : JointTaxAccount) :=
  reportableIncome q > 15000000 || spouseReduction false q > 750000
def deliveredOrder (q : JointTaxAccount) (o : SpouseTaxOrder) : Option Date := do
  guard o.orderDated.valid
  let effective := fun (d : Date) => d.valid && o.orderDated.stamp ≤ d.stamp && d.stamp ≤ q.asOf.stamp
  let received := o.receivedAndAcknowledged.filter effective
  let some first := o.servedFTB.filter effective | received
  return Procedure.earlier first received
def eligibleCourtOrder (q : JointTaxAccount) :=
  unpaidJointDebt false q && reportableIncome q > 0 && q.order.any (fun o =>
    o.forum != .other && o.eachYearSeparatelyStated && (deliveredOrder q o).isSome &&
    o.ratioDenominator > 0 && o.ratioNumerator * reportableIncome q == o.ratioDenominator * spouseIncome q &&
    (!requiresCertificate q || o.certificateObtainedAndFiledInCourt))
def showedNoKnowledge (s : SpouseTaxRequest) :=
  !s.knowsOfNonpaymentAtFiling && !s.prudentPersonWouldKnowAtFiling && s.absenceOfKnowledgeAndReasonEstablished
def firstRevisionDate (q : JointTaxAccount) :=
  ((q.request.bind (·.otherSpouseNotified)).filter (fun d => d.valid && d.stamp ≤ q.asOf.stamp)).map (plusDays 30)
def meetsRevisionDelay (q : JointTaxAccount) (on : Date) :=
  on.valid && on.stamp ≤ q.asOf.stamp && (firstRevisionDate q).any (·.stamp ≤ on.stamp)
def agencyCanRevise (q : JointTaxAccount) :=
  unpaidJointDebt true q && reportableIncome q > 0 && q.request.any (fun r =>
    !r.yearClosedByLimitationsResJudicataOrOtherwise && showedNoKnowledge r &&
    r.inequitableUnderAllCircumstances && meetsRevisionDelay q (r.determinationOn.getD q.asOf))
def revisionAppealEnd (q : JointTaxAccount) : Option Date := do
  let r ← q.request
  let decided ← r.determinationOn
  let sent ← r.actionMailedToBothOn
  guard (q.jointReturnBySpouses && q.asOf.valid && decided.valid && sent.valid &&
    r.appealsByEitherSpouseUnder19045.all Date.valid &&
    decided.stamp ≤ sent.stamp && sent.stamp ≤ q.asOf.stamp)
  withClosures (plusDays 30 sent) q.closures
def revisionAppealed (q : JointTaxAccount) :=
  (revisionAppealEnd q).any (fun last => q.request.any (fun r =>
    r.appealsByEitherSpouseUnder19045.any (fun d => d.valid && d.stamp ≤ q.asOf.stamp &&
      r.actionMailedToBothOn.any (·.stamp ≤ d.stamp) && d.stamp ≤ last.stamp)))
def finalRevisionAction (q : JointTaxAccount) :=
  (revisionAppealEnd q).any (fun d => d.stamp < q.asOf.stamp) && !revisionAppealed q

def jointRevisionRows (src : String) (q : JointTaxAccount) : Plan RegionalEffect :=
  let joint := q.jointReturnBySpouses
  let community := q.income.filter liableForCommunityIncome
  let proposed := joint && q.order.any (·.forum != .other)
  let served := q.order.bind (deliveredOrder q)
  let ordered := eligibleCourtOrder q
  let requested := joint && q.request.isSome
  let possible := agencyCanRevise q
  let grant := possible && q.request.any (fun r => r.granted && r.determinationOn.isSome)
  let agency := requested && unpaidJointDebt true q
  let ratio (eligible : Bool) :=
    [clause eligible False (RegionalEffect.instruction "Retain liability on own earnings and exclusively controlled income. Apportion annual tax, penalties and interest by reportable gross income earned or managed and controlled."),
     clause (eligible && reportableIncome q > 0) False (regionalMoney (allocatedDebt q)),
     clause (eligible && reportableIncome q == 0) False (.review "A positive reportable gross denominator is required.") ]
  let date (d : Option Date) := clause d.isSome False (RegionalEffect.deadline (d.getD q.asOf))
  ⟨src,[
    regionalRow (!community.isEmpty) "Taxable spouse and spouse who directs, receives or spends the community income are liable for Part 10 tax on it." ++
      regionalAmount (!community.isEmpty) ((community.map (·.part10TaxOnItemCents)).sum),
    [clause joint False (.instruction "Joint return creates joint and several liability on aggregate income. A dissolution or registered partnership termination order may revise it."),
     clause ordered False (regionalMoney (spouseMinimum false q))],
    ratio proposed,
    regionalRow proposed "Apply each of the order conditions.",
    regionalRow proposed "The order must state separate liabilities for each revised year.",
    [clause proposed False (.instruction "Only an unpaid amount may be revised."),
     clause ordered False (regionalMoney (spouseReduction false q))],
    [clause proposed False (.instruction "Service on FTB or acknowledgment of receipt makes an otherwise valid order effective."),
     clause ordered False (.begins (served.getD q.asOf))],
    [clause (proposed && requiresCertificate q) False (.instruction "Above $150,000 reportable gross or $7,500 relief obtain FTB clearance and file the certificate with the court."),
     clause (proposed && !requiresCertificate q && annualJointDebt q-q.alreadyPaidCents > 750000) False
       (.review "FTB Publication 714 also instructs applicants owing over $7,500 to request clearance.")],
    [clause possible False (.instruction "FTB may revise this spouse's liability, including penalties and interest."),
     clause grant False (regionalMoney (spouseMinimum true q)),
     clause (requested && q.request.any (·.granted) && !grant) False (.review "Reconcile the reported grant with the liability, notice, proof and effective dates.")],
    regionalRow agency "Respect the own-income and prior-payment floors.",
    ratio agency,
    regionalRow agency "Relief cannot reduce liability below payments made and available other-year credits." ++
      regionalAmount agency (paidBeforeRelief true q),
    [clause requested (!q.request.any showedNoKnowledge) (.instruction "No actual knowledge or reason for a reasonably prudent person to know of nonpayment at filing established.")],
    regionalRow joint "Attribute gross items without community-property rules." ++ regionalAmount joint (spouseIncome q),
    [clause requested False (.instruction "Consider whether liability would be inequitable in all circumstances. Wait at least thirty days after notice to the other spouse. Treat the determination as §19044 protest action appealable by either spouse."),
     date (firstRevisionDate q),date (revisionAppealEnd q),
     clause (revisionAppealed q) False (.instruction "Timely appeal forestalls finality."),
     clause (finalRevisionAction q) False (.instruction "The determination became final after the appeal period.")],
    [clause requested (q.request.any (·.yearClosedByLimitationsResJudicataOrOtherwise))
       (.instruction "This route applies to open taxable years under this part.")]]⟩
def jointRevisionExample : JointTaxAccount :=
  ⟨⟨2025,9,7⟩,true,[⟨6000000,true,false,true,true,false,500000⟩,⟨9000000,false,false,true,false,true,750000⟩],
    1250000,0,480000,40000,
    some ⟨.dissolutionOfMarriage,⟨2025,6,18⟩,true,2,5,some ⟨2025,6,26⟩,none,false⟩,
    some ⟨false,false,true,true,some ⟨2025,7,1⟩,some ⟨2025,7,31⟩,true,some ⟨2025,8,7⟩,[⟨2025,9,6⟩],false⟩,none⟩
theorem spouse_thresholds_and_paid_floor :
    let q := jointRevisionExample
    eligibleCourtOrder q ∧ ¬requiresCertificate q ∧
    ¬eligibleCourtOrder {q with taxDueCents := q.taxDueCents+5} ∧
    spouseMinimum false q = 500000 ∧ spouseMinimum true q = 520000 ∧
    agencyCanRevise q ∧ ¬meetsRevisionDelay q ⟨2025,7,30⟩ ∧
    revisionAppealed q ∧ ¬finalRevisionAction q := by decide +kernel
end TaxLaw.StateProcedureLaw
