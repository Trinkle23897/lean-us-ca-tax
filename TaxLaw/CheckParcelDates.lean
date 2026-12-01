import TaxLaw.CheckAlternatives
import TaxLaw.Transfers
import TaxLaw.RedeemingInInstallments
import TaxLaw.SiteSystems
import TaxLaw.SaleAgreement

namespace TaxLaw.CheckParcelDates
open Lean StatutoryCheck
open California (Date)

/-- When a transfer was never recorded, its operative date and the date
    the transferee acquired ownership for the disaster procedure can differ. -/
structure Notice where
  grandparentToGrandchild : Bool
  transfer : Date
  acquired : Date
  fire : Date
  governorProclaimed : Bool
  event : Realty.FireRelief
  mailed : Date
  claimFiled : Date
  movedAndFiledExemption : Option (Date × Date)
  deriving Repr, ToJson, FromJson

structure Deadlines where
  sixMonthClaim : Bool
  threeYearFireClaim : Bool
  timelyHomeExemption : Option Bool
  timelyOccupancy : Option Bool
  deriving Repr, ToJson, DecidableEq

def noticeValid (x : Notice) :=
  let e := x.event
  [x.transfer, x.acquired, e.emergency, e.assessmentIssued, e.determination, x.mailed, x.claimFiled].all Date.valid &&
    x.fire.valid2025 && e.emergency.year == 2025 &&
    x.transfer.stamp ≤ x.acquired.stamp && x.acquired.stamp ≤ e.determination.stamp &&
    x.transfer.stamp ≤ e.assessmentIssued.stamp && e.assessmentIssued.stamp ≤ x.mailed.stamp &&
    x.mailed.stamp ≤ x.claimFiled.stamp && x.claimFiled.stamp ≤ e.determination.stamp &&
    x.fire.stamp ≤ e.determination.stamp &&
    x.movedAndFiledExemption.all (fun (a,b) => a.valid && b.valid &&
      a.stamp ≤ e.determination.stamp && b.stamp ≤ e.determination.stamp)

def thisTransfer (old : Bool) (x : Notice) :=
  if old then
    (if x.grandparentToGrandchild then 19960327 else 19861106) ≤ x.transfer.stamp &&
      x.transfer.stamp < 20210216
  else decide (20210216 ≤ x.transfer.stamp)

def disasterWindow (old : Bool) (x : Notice) :=
  Realty.fireConditions x.acquired x.event && x.governorProclaimed &&
    (!old || x.transfer.stamp < x.fire.stamp)

def eligibleNotice (old : Bool) (x : Notice) : Prop :=
  x.governorProclaimed ∧ x.event.reassessedUnder170 ∧ x.event.incident ≠ .other ∧
  x.event.unrecordedChange ∧ (old → x.transfer.stamp < x.fire.stamp) ∧
  x.event.emergency.stamp ≤ x.acquired.stamp ∧
  x.event.emergency.stamp ≤ x.event.assessmentIssued.stamp ∧
  20260101 ≤ x.event.determination.stamp

theorem disaster_window (old : Bool) (x : Notice) :
    disasterWindow old x = true ↔ eligibleNotice old x := by
  simp [disasterWindow, eligibleNotice, Realty.fireConditions]
  grind

def timeTests (old special : Bool) (x : Notice) : Deadlines :=
  let extend := special && x.claimFiled.stamp < 20310101
  let home := if old then none else x.movedAndFiledExemption
  ⟨Procedure.withinMonths x.mailed 6 x.claimFiled,
   extend && Procedure.withinMonths x.mailed 36 x.claimFiled,
   home.map fun (_,f) => Procedure.withinMonths x.transfer 12 f ||
     (extend && f.stamp < 20310101 && Procedure.withinMonths x.mailed 12 f),
   home.map fun (m,_) => decide (m.stamp ≤ (Procedure.months x.transfer 12).stamp)⟩

private def badNotice : Outcome Deadlines :=
  .needs "Check the 2025 disaster, issuance, mailing, filing, acquisition and determination dates."

def determine (old : Bool) (x : Notice) : Outcome Deadlines :=
  if !noticeValid x then badNotice
  else if !thisTransfer old x then .outside
  else if disasterWindow old x then .special (timeTests old true x)
  else .ordinary (timeTests old false x)

def noticeLaw (old : Bool) (x : Notice) (v : Outcome Deadlines) : Prop :=
  (¬noticeValid x ∧ v = badNotice) ∨ (noticeValid x ∧
   ((¬thisTransfer old x ∧ v = .outside) ∨ (thisTransfer old x ∧
     ((eligibleNotice old x ∧ v = .special (timeTests old true x)) ∨
      (¬eligibleNotice old x ∧ v = .ordinary (timeTests old false x))))))

theorem statutory_notice (old : Bool) (x : Notice) (v : Outcome Deadlines) :
    determine old x = v ↔ noticeLaw old x v := by
  simp only [determine, noticeLaw, ← disaster_window]
  grind

theorem separate_deadlines (old special : Bool) (x : Notice) :
    ((timeTests old special x).threeYearFireClaim = true ↔
      special ∧ x.mailed.stamp ≤ x.claimFiled.stamp ∧
      x.claimFiled.stamp ≤ (Procedure.months x.mailed 36).stamp ∧ x.claimFiled.stamp < 20310101) ∧
    (timeTests false special x).timelyOccupancy =
      x.movedAndFiledExemption.map (fun (m,_) => decide (m.stamp ≤ (Procedure.months x.transfer 12).stamp)) := by
  simp [timeTests, Procedure.withinMonths]
  grind

def eaton (old : Bool) : Notice where
  grandparentToGrandchild := false
  transfer := if old then ⟨2020,3,1⟩ else ⟨2025,2,16⟩
  acquired := ⟨2025,2,16⟩
  fire := ⟨2025,1,7⟩
  governorProclaimed := true
  event := ⟨.eaton,true,⟨2025,1,7⟩,true,⟨2025,12,9⟩,⟨2026,12,13⟩⟩
  mailed := ⟨2025,12,12⟩
  claimFiled := ⟨2026,12,12⟩
  movedAndFiledExemption := if old then none else some (⟨2026,2,17⟩,⟨2026,12,12⟩)

theorem fire_preserves_occupancy_limit :
    determine true (eaton true) = .special ⟨false,true,none,none⟩ ∧
    determine false (eaton false) = .special ⟨false,true,some true,some false⟩ ∧
    determine false {eaton false with movedAndFiledExemption := some (⟨2020,1,1⟩,⟨2026,12,12⟩)} =
      .special ⟨false,true,some true,some true⟩ ∧
    determine true (eaton false) = .outside := by decide +kernel

def family (old : Bool) := rule (noticeLaw old) (determine old) (statutory_notice old) (eaton old)

/-- RTC §4222.5. The September deadline belongs to the fiscal year
    following the disaster. The plan requirement follows the request date. -/
def deadline (event : Date) : Date :=
  let year := Supp.fiscal event + 1
  -- September 1, 2025 was Labor Day. September 1, 2026 is a Tuesday.
  ⟨year, 9, if year == 2025 then 2 else 1⟩

def authorized (r : OwnerRedemption.Disaster) : Prop :=
  r.eligibleEmergencyCounty ∧ r.substantial194DamageInCountyAccepted ∧ ¬r.otherDisasterRelief ∧
  (r.existingPlan ∨ (20260101 ≤ r.request.stamp ∧ r.applicationAlreadySubmitted)) ∧
  r.request.stamp ≤ r.verifiedFollowingSeptember.stamp

theorem plan_change (r : OwnerRedemption.Disaster) (ok : r.request.valid = true) :
    OwnerRedemption.permitsDelay r = true ↔ authorized r := by
  have date : 20260101 ≤ r.request.stamp ↔ 2026 ≤ r.request.year := by
    simp [Date.valid] at ok
    simp [Date.stamp]
    grind
  simp [OwnerRedemption.permitsDelay, authorized, date]
  grind

structure Deferral where
  applicationBy : Date
  paymentDue : Date
  cents : Nat
  deriving Repr, ToJson, DecidableEq

def validPlan (x : StateProcedureLaw.PlanDisasterYear) :=
  x.event.valid2025 && x.request.request.valid && x.event.stamp ≤ x.request.request.stamp &&
    x.request.verifiedFollowingSeptember == deadline x.event && x.installmentDue.valid &&
    (x.request.collectorGranted || x.request.assessedInterestCents == 0)

private def checkPlan : Outcome Deferral :=
  .needs "Verify the dates, the collector's decision and any interest."

def delay (x : StateProcedureLaw.PlanDisasterYear) : Outcome Deferral :=
  let r := x.request
  if !validPlan x then checkPlan
  else if !OwnerRedemption.permitsDelay r then
    if r.collectorGranted then checkPlan else .outside
  else if r.collectorGranted then
    .special ⟨deadline x.event, Procedure.months x.installmentDue 12, x.deferredAmount + r.assessedInterestCents⟩
  else .ordinary ⟨deadline x.event, x.installmentDue, x.deferredAmount⟩

def delayLaw (x : StateProcedureLaw.PlanDisasterYear) (v : Outcome Deferral) : Prop :=
  let r := x.request
  (¬validPlan x ∧ v = checkPlan) ∨ (validPlan x ∧
   ((¬authorized r ∧ v = (if r.collectorGranted then checkPlan else .outside)) ∨
    (authorized r ∧ r.collectorGranted ∧ v =
      .special ⟨deadline x.event, Procedure.months x.installmentDue 12, x.deferredAmount + r.assessedInterestCents⟩) ∨
    (authorized r ∧ ¬r.collectorGranted ∧ v = .ordinary ⟨deadline x.event, x.installmentDue, x.deferredAmount⟩)))

theorem collector_may_defer (x : StateProcedureLaw.PlanDisasterYear) (v : Outcome Deferral) :
    delay x = v ↔ delayLaw x v := by
  by_cases h : validPlan x
  · have ok : x.request.request.valid := by simp [validPlan] at h; grind
    simp [delay, delayLaw, h, ← plan_change x.request ok]
    grind
  · simp [delay, delayLaw, h]
    exact eq_comm

def newPlan : StateProcedureLaw.PlanDisasterYear :=
  ⟨⟨2025,7,1⟩,⟨⟨2026,9,1⟩,⟨2026,9,1⟩,true,false,true,true,false,true,500⟩,⟨2026,12,10⟩,20000⟩

theorem july_changes_filing_year :
    deadline ⟨2025,6,30⟩ = ⟨2025,9,2⟩ ∧
    delay newPlan = .special ⟨⟨2026,9,1⟩,⟨2027,12,10⟩,20500⟩ ∧
    delay {newPlan with request := {newPlan.request with
      request := ⟨2025,12,31⟩, collectorGranted := false, assessedInterestCents := 0}} = .outside := by
  decide +kernel

def redemption := rule delayLaw delay collector_may_defer newPlan

/-- Date and value of the exclusion for an initial purchaser in 2025. -/
structure Purchase where
  installed : Date
  bought : Date
  filed : Date
  system : Build.Installation
  countyHolidays : List Date
  saturdayOpenByOrdinance : Bool
  deriving Repr, ToJson, FromJson

structure SolarValue where
  effectiveFrom : Date
  excludedValueCents : Nat
  deriving Repr, DecidableEq, ToJson

def purchaseDeadline (q : Purchase) :=
  let nominal := Procedure.months q.bought 36
  if !q.saturdayOpenByOrdinance then Returns.following nominal q.countyHolidays
  else ((List.range 32).map (fun n => California.Statute.plusDays n nominal)).find?
    (fun d => d.valid && civilDay d % 7 < 6 && !q.countyHolidays.contains d)

def purchaseValid (q : Purchase) :=
  q.installed.valid2025 && q.bought.valid2025 && q.filed.valid &&
    q.installed.stamp ≤ q.bought.stamp && q.bought.stamp ≤ q.filed.stamp &&
    q.system.firstPurchase.isSome && q.countyHolidays.all Date.valid && (purchaseDeadline q).isSome

private def checkPurchase : Outcome SolarValue :=
  .needs "Check initial installation and purchase in 2025, the initial buyer and the claim date."

def initialBuyer (q : Purchase) : Outcome SolarValue :=
  let value := Build.excluded2025 q.system
  if !purchaseValid q then checkPurchase
  else if !Build.solarType q.system.kind || value == 0 then .outside
  else if (purchaseDeadline q).any (fun d => q.filed.stamp ≤ d.stamp) then .ordinary ⟨q.bought,value⟩
  else .special ⟨⟨q.filed.year,1,1⟩,value⟩

def purchaseLaw (q : Purchase) (v : Outcome SolarValue) : Prop :=
  let value := Build.excluded2025 q.system
  let late := ∃ d, purchaseDeadline q = some d ∧ d.stamp < q.filed.stamp
  (¬purchaseValid q ∧ v = checkPurchase) ∨
  (purchaseValid q ∧ ((v = .outside ∧ (¬Build.solarType q.system.kind ∨ value = 0)) ∨
    (Build.solarType q.system.kind ∧ value > 0 ∧
      ((late ∧ v = .special ⟨⟨q.filed.year,1,1⟩,value⟩) ∨
       (¬late ∧ v = .ordinary ⟨q.bought,value⟩)))))

theorem solar_start (q : Purchase) (v : Outcome SolarValue) :
    initialBuyer q = v ↔ purchaseLaw q v := by
  cases e : purchaseDeadline q with
  | none =>
    have invalid : purchaseValid q = false := by simp [purchaseValid, e]
    simp [initialBuyer, purchaseLaw, invalid]
    exact eq_comm
  | some date => simp [initialBuyer, purchaseLaw, e]; grind

def purchase : Purchase :=
  ⟨⟨2025,3,4⟩,⟨2025,8,12⟩,⟨2028,8,14⟩,
    ⟨.solar true false true .shared,18000,false,some ⟨true,true,false,true,1500⟩⟩,[],false⟩

theorem late_initial_claim :
    initialBuyer purchase = .ordinary ⟨⟨2025,8,12⟩,1200000⟩ ∧
    initialBuyer {purchase with saturdayOpenByOrdinance := true} = .special ⟨⟨2028,1,1⟩,1200000⟩ ∧
    initialBuyer {purchase with filed := ⟨2028,8,15⟩} = .special ⟨⟨2028,1,1⟩,1200000⟩ := by
  decide +kernel

def solar := rule purchaseLaw initialBuyer solar_start purchase

/-- Conditions imposed by RTC §3794.3 on the board's decision. Other
    conditions for consummating the sale are separate. -/
structure SaleDecision where
  boardRequirementMet : Bool
  petitionDeadline : Option Date
  deriving Repr, ToJson, DecidableEq

def approved (q : DefaultSale.Approval) : Prop :=
  q.approves ∧ (2026 ≤ q.decision.year →
    q.hearingProperlyNoticedAndHeld ∧ q.statutoryFindingOnSubstantialEvidence ∧
    (q.price ≥ q.typicalTaxSaleValue ∨ q.typicalTaxSaleValue < q.toRedeem4102))

private def decisionDate : Outcome SaleDecision :=
  .needs "Use the board's 2025 or 2026 determination date."

structure CourtReview extends DefaultSale.Approval where
  courtHolidays : List Date
  deriving Repr, ToJson, FromJson

def petitionBy (q : CourtReview) :=
  (DefaultSale.courtDay q.toApproval).bind (fun d => Returns.following d q.courtHolidays)

def heard (q : CourtReview) :=
  q.decision.valid && q.courtHolidays.all Date.valid &&
    (q.decision.year == 2025 || (q.decision.year == 2026 && (petitionBy q).isSome))

def atDecision (q : CourtReview) : Outcome SaleDecision :=
  if heard q then .ordinary ⟨DefaultSale.boardApplies q.toApproval, petitionBy q⟩ else decisionDate

def boardLaw (q : CourtReview) (v : Outcome SaleDecision) : Prop :=
  (¬heard q ∧ v = decisionDate) ∨ (heard q ∧ ∃ a : SaleDecision, v = .ordinary a ∧
    (a.boardRequirementMet = true ↔ approved q.toApproval) ∧
    a.petitionDeadline = if q.decision.year < 2026 then none
      else Returns.following (California.Statute.plusDays 45 q.decision) q.courtHolidays)

theorem approval_and_review (q : CourtReview) (v : Outcome SaleDecision) :
    atDecision q = v ↔ boardLaw q v := by
  have cond : DefaultSale.boardApplies q.toApproval = true ↔ approved q.toApproval := by
    simp [DefaultSale.boardApplies, DefaultSale.oneFinding, approved]
    grind
  have due : petitionBy q =
      if q.decision.year < 2026 then none else Returns.following (California.Statute.plusDays 45 q.decision) q.courtHolidays := by
    simp [petitionBy, DefaultSale.courtDay]
    split <;> grind
  simp only [atDecision, boardLaw, ← cond, ← due]
  split
  · constructor
    · rintro rfl
      exact Or.inr ⟨by assumption,_,rfl,Iff.rfl,rfl⟩
    · rintro (⟨h,_⟩ | ⟨_,⟨_,_⟩,rfl,a,d⟩) <;> grind
  · grind

def approval : CourtReview :=
  ⟨⟨⟨2025,12,31⟩,true,false,false,1000,1100,1100⟩,[⟨2026,2,16⟩]⟩

theorem january_approval :
    atDecision approval = .ordinary ⟨true,none⟩ ∧
    atDecision {approval with decision := ⟨2026,1,1⟩} =
      .ordinary ⟨false,some ⟨2026,2,17⟩⟩ := by decide +kernel

def board := rule boardLaw atDecision approval_and_review approval

end TaxLaw.CheckParcelDates
