import TaxLaw.ExciseManagedAudit

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Days)

structure Applicability where
  inThisPart : Bool
  partNumber : Nat
  contraryContext : Bool
  deriving Repr, ToJson, FromJson

def administrationRows (src agency : String) (a : Applicability) : Plan Effect :=
  ⟨src,[[clause True False (.instruction (agency ++ " administers this article.")),
    clause a.inThisPart a.contraryContext (.instruction "Apply the provisions of this article.")]]⟩
def franchiseScope (x : Applicability) := x.partNumber == 10 || x.partNumber == 11
def franchiseScopeRows (src : String) (a : Applicability) : Plan Effect :=
  ⟨src,[[clause True False (.instruction "The FTB administers this part."),
         clause (franchiseScope a) a.contraryContext (.instruction "Apply these rights to this part.")],
        [clause True False (.instruction "Board means the Franchise Tax Board.")]]⟩

-- Intersect the pendency of the stay with the period under examination.
-- A limitation clock stops while independent interest and penalty charges run.
structure TaxStay where
  complaintOrProblem : Bool
  sufferedIrreparableLoss : Bool
  facingIrreparableLoss : Bool
  fromAgencyAction : Bool
  period : Days
  actualStay : Option Days
  interestOtherwiseCents : Nat
  penaltiesOtherwiseCents : Nat
  deriving Repr, ToJson, FromJson

def shouldIntervene (s : TaxStay) :=
  s.fromAgencyAction && (s.sufferedIrreparableLoss || s.facingIrreparableLoss)
def stayDates (s : TaxStay) :=
  s.period.first ≤ s.period.afterLast && s.actualStay.all (fun w => w.first ≤ w.afterLast)
def pendingDays (s : TaxStay) :=
  let w := s.actualStay.getD ⟨0,0⟩
  min w.afterLast s.period.afterLast - max w.first s.period.first
def continuingCharges (s : TaxStay) := s.interestOtherwiseCents+s.penaltiesOtherwiseCents

theorem stay_tolls_only_intersection (s : TaxStay) (d : Days) :
    pendingDays {s with actualStay := some d} ≤ d.afterLast-d.first ∧
    pendingDays {s with actualStay := some d} ≤ s.period.afterLast-s.period.first ∧
    continuingCharges {s with actualStay := some d} = continuingCharges s := by
  refine ⟨?_,?_,rfl⟩
  · change min d.afterLast s.period.afterLast - max d.first s.period.first ≤ d.afterLast-d.first
    omega
  · change min d.afterLast s.period.afterLast - max d.first s.period.first ≤ s.period.afterLast-s.period.first
    omega

def advocateActions (s : TaxStay) : List (Norm Effect) :=
  [clause True False (.instruction "Establish a Taxpayers' Rights Advocate."),
   clause s.complaintOrProblem False (.instruction "Advocate or designee facilitates resolution, including treatment complaints."),
   clause (shouldIntervene s) False (.instruction "Advocate or designee is responsible for staying actions."),
   clause (stayDates s ∧ s.actualStay.isSome) False (.days (pendingDays s)),
   clause (stayDates s ∧ s.actualStay.isSome) False (.cents (continuingCharges s)),
   clause (¬stayDates s) False (.review "Check the actual stay and measurement period.")]
def advocateRows (src reportsTo : String) (s : TaxStay) : Plan Effect :=
  ⟨src,[advocateActions s,[clause True False
    (.instruction ("The advocate reports directly to the " ++ reportsTo ++ "."))]]⟩
def overlappingStay : TaxStay :=
  ⟨true,false,true,true,⟨1,11⟩,some ⟨8,15⟩,125,250⟩
theorem intervention_is_separate :
    pendingDays overlappingStay = 3 ∧
    pendingDays {overlappingStay with actualStay := none} = 0 ∧
    shouldIntervene {overlappingStay with actualStay := none} := by decide +kernel

structure Hearing where
  authorityConvened : Bool
  beforeFullBoard : Bool
  industryAndIndividualsMayPropose : Bool
  proposalsAddressThisRevenueLaw : Bool
  deriving Repr, ToJson, FromJson
def countedHearing (board : Bool) (h : Hearing) :=
  h.authorityConvened && (!board || h.beforeFullBoard) &&
    h.industryAndIndividualsMayPropose && h.proposalsAddressThisRevenueLaw
def hearingsNeeded (required : Nat) (board : Bool) (year : List Hearing) :=
  required - (year.filter (countedHearing board)).length

def hearingRows (src : String) (required : Nat) (board : Bool) (year : List Hearing) : Plan Effect :=
  let missing := hearingsNeeded required board year
  ⟨src,[[
    clause True False (.instruction "Hear industry and individual proposals on voluntary compliance and relations with government."),
    clause board False (.instruction "Hear proposals before the full board."),
    clause (missing > 0) False (.instruction ("Additional hearings this year required: " ++ toString missing)),
    clause (missing = 0) False (.instruction "Annual hearing count met.")]]⟩

theorem annual_and_twice_yearly :
    let one := [Hearing.mk true true true true]
    hearingsNeeded 1 true one = 0 ∧ hearingsNeeded 2 true one = 1 ∧
    hearingsNeeded 1 true [⟨true,false,true,true⟩] = 1 := by decide +kernel

structure StaffMetric where
  revenueAssessedOrCollected : Bool
  individualEvaluation : Bool
  suggestedOrImposedProductionQuotaOrGoal : Bool
  accountsReceivableGoal : Bool
  productivityAndTimeUse : Bool
  deriving Repr, ToJson, FromJson
def impermissible (allowsAR : Bool) (q : StaffMetric) :=
  q.revenueAssessedOrCollected && (q.individualEvaluation ||
    (q.suggestedOrImposedProductionQuotaOrGoal && !(allowsAR && q.accountsReceivableGoal)))

theorem receivables_never_justify_evaluation (allowsAR : Bool) (q : StaffMetric)
    (useRevenue : q.revenueAssessedOrCollected) (evaluates : q.individualEvaluation) :
    impermissible allowsAR q = true := by simp [impermissible,useRevenue,evaluates]

def quotas (src report : String) (allowsAR : Bool) (q : StaffMetric) : Plan Effect :=
  let ordinary := [
    [clause (impermissible allowsAR q) False (Effect.instruction "Prohibited use of revenue collected or assessed.")],
    [clause (q.individualEvaluation ∧ q.revenueAssessedOrCollected) False
        (.instruction "Do not evaluate individual officers or employees using revenue.")],
    [clause (q.suggestedOrImposedProductionQuotaOrGoal ∧ q.revenueAssessedOrCollected)
       (allowsAR && q.accountsReceivableGoal) (.instruction "Do not impose or suggest a revenue production quota or goal.")],
    [clause True False (.instruction ("Certify annually against prohibited revenue uses in " ++ report ++ "."))]]
  let productivity := [clause q.productivityAndTimeUse (impermissible allowsAR q)
       (Effect.instruction "Permits productivity and time-use goals and evaluations.")]
  ⟨src,if allowsAR then ordinary ++ [productivity] else ordinary⟩

def receivablesOnly : StaffMetric := ⟨true,false,true,true,false⟩
theorem some_acts_forbid_receivables_quotas :
    impermissible true receivablesOnly = false ∧
    impermissible false receivablesOnly := by decide +kernel

inductive PendingIssue where
  | redetermination | refund | amendedReturnRefund | protest | appeal | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure PendingCase where
  issue : PendingIssue
  elapsedDays : Nat
  applicableStandard : Option Nat
  deriving Repr, ToJson, FromJson
def planCovers (ftb : Bool) (q : PendingCase) :=
  q.issue == .amendedReturnRefund ||
   (if ftb then q.issue == .protest || q.issue == .appeal
    else q.issue == .redetermination || q.issue == .refund)
def specialReview (ftb : Bool) (q : PendingCase) :=
  planCovers ftb q && q.applicableStandard.any (· < q.elapsedDays)

def promptRows (src partners : String) (ftb : Bool) (q : PendingCase) : Plan Effect :=
  ⟨src,[[
   clause True False (.instruction ("Set standard timeframes and a plan for faster resolution in cooperation with the Advocate, " ++
     partners ++ "interested payer groups.")),
   clause ftb False (.deadline ⟨1989,7,1⟩),
   clause (planCovers ftb q ∧ q.applicableStandard.isNone) False (.review "Obtain the appropriate time standard."),
   clause (specialReview ftb q) False (.instruction "Conduct special review under the time-reduction plan.")]]⟩

theorem exceeding_time_required (ftb : Bool) (q : PendingCase) :
    specialReview ftb {q with applicableStandard := some q.elapsedDays} = false := by
  simp [specialReview]

end TaxLaw.StateProcedureLaw
