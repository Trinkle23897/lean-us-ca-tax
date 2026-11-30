import TaxLaw.JeopardyIncomeDemand
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive JeopardySecurity where
  | bond (conditionedOnPaymentAfterFinalDemand : Bool)
  | other (deemedNecessaryCents : Nat)
  | none
  deriving Repr, ToJson, FromJson
structure StayOfCollection where
  demand : IncomeDemand
  finalOn : Option Date
  noticeAndDemandAfterFinal : Option Date
  postedOn : Option Date
  requestedCents : Nat
  interestThroughPaymentCents : Nat
  security : JeopardySecurity
  postedCents : Nat
  waivedCents : Nat
  paidOnWaiverCents : Nat
  abatedUnwaivedCents : Nat
  abatedWaivedCents : Nat
  reductionRequested : Bool
  findsNoJeopardyOn : Option Date
  agencyStayCents : Nat
  -- For one assessed portion, supply the dates actually affected by
  -- filed security or a discretionary stay, ending on release.
  stayedDays : List PendingPeriod
  baselineCollectionPeriod : Option (Date × Date)
  deriving Repr, ToJson, FromJson
def beforeFinalAssessment (x : StayOfCollection) (d : Date) :=
  d.valid && d.stamp ≤ x.demand.today.stamp && x.demand.articleAssessmentOn.any (·.stamp ≤ d.stamp) &&
    x.finalOn.all (fun fin => fin.valid && d.stamp < fin.stamp)
def wholeBond (x : StayOfCollection) := x.requestedCents + x.interestThroughPaymentCents
def sufficientSecurity (x : StayOfCollection) :=
  match x.security with
  | .none => false
  | .bond condition => condition && x.postedCents == wholeBond x
  | .other n => n > 0 && n ≤ 2 * wholeBond x && x.postedCents == n
def coveredByBond (x : StayOfCollection) :=
  authorizedJeopardyAssessment x.demand && 0 < x.requestedCents &&
    x.requestedCents ≤ jeopardyTotal x.demand && sufficientSecurity x &&
    x.postedOn.any (beforeFinalAssessment x)
def validStayChanges (x : StayOfCollection) :=
  x.waivedCents + x.abatedUnwaivedCents ≤ x.requestedCents &&
    x.paidOnWaiverCents + x.abatedWaivedCents ≤ x.waivedCents
def stillSecured (x : StayOfCollection) :=
  x.requestedCents-x.waivedCents-x.abatedUnwaivedCents
def reductionBase (x : StayOfCollection) :=
  x.paidOnWaiverCents + x.abatedUnwaivedCents + x.abatedWaivedCents
def paymentConditionReached (x : StayOfCollection) :=
  x.noticeAndDemandAfterFinal.any (fun n => n.valid && n.stamp ≤ x.demand.today.stamp &&
    x.finalOn.any (fun d => d.valid && d.stamp ≤ n.stamp))
theorem bond_reduction_cannot_exceed_cover (x : StayOfCollection) (h : validStayChanges x) :
    stillSecured x + reductionBase x ≤ x.requestedCents := by
  simp only [validStayChanges,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold stillSecured reductionBase
  omega
def reducedIncomeSecurity (x : StayOfCollection) : Rat :=
  let posted : Rat := x.postedCents
  if x.reductionRequested then
    posted * ((x.requestedCents-reductionBase x : Nat) : Rat) / (x.requestedCents : Rat)
  else posted
def noLongerJeopardized (x : StayOfCollection) :=
  authorizedJeopardyAssessment x.demand && x.findsNoJeopardyOn.any (beforeFinalAssessment x)
def agencyCollectionStay (x : StayOfCollection) :=
  noLongerJeopardized x && 0 < x.agencyStayCents && x.agencyStayCents ≤ jeopardyTotal x.demand
def limitationDuringStay (x : StayOfCollection) : Option Remedy.Expiry := do
  let (first,untilDay) ← x.baselineCollectionPeriod
  let authorized (p : PendingPeriod) :=
     (coveredByBond x && x.postedOn.any (fun d => d.stamp ≤ p.first.stamp)) ||
       (agencyCollectionStay x && x.findsNoJeopardyOn.any (fun d => d.stamp ≤ p.first.stamp))
  guard (first.valid && untilDay.valid && first.stamp ≤ untilDay.stamp &&
    x.stayedDays.all (fun p => validPendingPeriod p && authorized p))
  let stays := x.stayedDays.filterMap (fun p => suspensionUntil p 0 x.demand.today)
  return stayedLimit first untilDay stays
def incomeStayRows (src : String) (x : StayOfCollection) : Plan RegionalEffect :=
  let q := x.demand
  let assessed := authorizedJeopardyAssessment q
  let available := assessed && beforeFinalAssessment x q.today
  let post := coveredByBond x
  let valid := post && validStayChanges x
  let adjust := valid && x.reductionRequested && reductionBase x > 0
  let stopped := post || agencyCollectionStay x
  let toll := limitationDuringStay x
  let cap := wholeBond x
  let observed := match toll with
    | some (.finite d) => RegionalEffect.deadline d
    | some _ => .instruction "Collection period remains open during the unresolved stay."
    | none => .review "Identify actual stay intervals for this portion and the original collection period."
  ⟨src,[
    regionalRow assessed "The assessment is immediately due. Subject to a stay and levy restrictions, collection proceedings may begin at once." ++
      regionalAmount assessed (jeopardyTotal q),
    [clause (available || post) False (.instruction "Before finality file a bond conditioned on payment upon the post-final notice and demand. Bond amount includes interest to payment."),
     clause (available || post) False (.cents cap),
     clause (available || post) False (.instruction "Alternative security in the amount FTB deems necessary is limited to twice that amount."),
     clause (available || post) False (.cents (2*cap)),
     clause (assessed && x.postedOn.isSome && !post) False (.review "Check timely filing, the bond condition and the security amount."),
     clause (valid && paymentConditionReached x && (match x.security with | .bond _ => true | _ => false))
       False (.instruction "Post-final notice and demand activates the bond payment condition for the outstanding covered amount.")],
    [clause post False (.instruction "Stay the secured amount upon filing. Taxpayer may waive all or part at any time."),
     clause valid False (.cents (stillSecured x)),
     clause adjust False (.instruction "Proportionately reduce the security on request after payment resulting from waiver or abatement."),
     clause adjust False (regionalMoney (reducedIncomeSecurity x)),
     clause (post && !validStayChanges x) False (.review "Reconcile the waived, paid and abated portions.")],
    regionalRow (noLongerJeopardized x) "Before finality FTB may stay all or part if jeopardy does not exist." ++
      regionalAmount (agencyCollectionStay x) x.agencyStayCents,
    [clause stopped False (.instruction "Toll the period for any collection action for the duration of the stay."),
     clause (stopped && !x.stayedDays.isEmpty) False observed]]⟩
def securedJeopardyAccount : StayOfCollection :=
  ⟨collectionThreat,some ⟨2026,6,30⟩,none,some ⟨2025,7,1⟩,50000,2000,.other 104000,104000,
   12000,4000,3000,1000,true,none,0,[⟨⟨2025,7,1⟩,some ⟨2025,7,4⟩⟩],
   some (⟨2025,6,30⟩,⟨2045,6,30⟩)⟩
theorem exact_double_limit_and_proportional_security :
    let q := securedJeopardyAccount
    coveredByBond q ∧ ¬coveredByBond {q with security := .other 104001,postedCents := 104001} ∧
    ¬coveredByBond {q with postedOn := q.finalOn} ∧ stillSecured q = 35000 ∧
    claimAt (decidePlan (incomeStayRows "19083" q)) 2 3 = some (.enacted (.cents 87360)) ∧
    limitationDuringStay q = some (.finite ⟨2045,7,4⟩) := by decide +kernel
end TaxLaw.StateProcedureLaw
