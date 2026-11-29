import TaxLaw.AssessmentError
namespace TaxLaw.RollRepair
open SourceReading Procedure Merchants Lean
def fiscalJune (late : Date) (following : Nat) : Date :=
 ⟨Supp.fiscal late+1+following,6,30⟩
inductive Excuse where
 | ordinary (reasonableBeyondControl care noWillfulNeglect : Bool)
 | inadvertent (shortNoticeMailed : Date)
 | courtOrder
 | shelter (documented qualifyingIssuer enforceable stayExceptEssential : Bool)
 | chiquita (hardshipAccepted beneathSiteFrom2022 dtscOrder : Bool)
 deriving Repr,ToJson,FromJson
def limitDay (late : Date) : Excuse → Option Date
 | .ordinary .. | .chiquita .. => some (fiscalJune late 4)
 | .shelter .. => some (fiscalJune late 0)
 | .courtOrder => none
 | .inadvertent d => some (California.Statute.plusDays 10 d)
def mayDrop (asOf late : Date) (full : Option Date) (reason : Excuse) :=
 let paid := full.any (fun d => (limitDay late reason).any (fun t => d.stamp≤t.stamp))
 match reason with
 | .ordinary b c k => b && c && k && paid
 | .inadvertent t => t.valid && t.stamp≤asOf.stamp && paid
 | .courtOrder => true
 | .shelter d i e s => d && i && e && s && paid
 | .chiquita a b c => asOf.stamp≥20251001 && a && b && c && paid
theorem hardship_cannot_cancel_principal (asOf late : Date) (a b c : Bool) :
 mayDrop asOf late none (.chiquita a b c) = false := by simp [mayDrop]
inductive Plan where
 | noPlan | redemption | escape
 deriving Repr,ToJson,FromJson,DecidableEq
structure LocalEvent where
 late : Date
 lookedAt : Date
 reason : Excuse
 fullPrincipalPaid : Option Date
 causeAndEvidenceDeterminationEstablished : Bool
 canceledByAuditorOrCollector : Bool
 charges : Nat
 eligibleExistingPlan : Plan
 timelyThroughJanuary7 : Bool
 losAngeles : Bool
 feet : Nat
 deriving Repr,ToJson,FromJson
structure Resolution where
 principalDeadline : Option Date
 canCancelCharges : Bool
 chargesLeft : Nat
 plan4217Protected : Bool
 plan48375Suspended : Bool
 deriving Repr,ToJson,DecidableEq
def suspends (x : LocalEvent) :=
 x.eligibleExistingPlan != .noPlan &&
 OwnerRedemption.landfill x.lookedAt x.losAngeles x.timelyThroughJanuary7 x.feet
def canCancel (x : LocalEvent) :=
 mayDrop x.lookedAt x.late x.fullPrincipalPaid x.reason
theorem radius_not_written_in_49852 (x : LocalEvent) (feet : Nat) :
 canCancel {x with feet:=feet} = canCancel x := rfl
def relief (x : LocalEvent) : Except String Resolution := do
 if !x.causeAndEvidenceDeterminationEstablished || !x.lookedAt.valid || !x.late.valid ||
    x.lookedAt.year<2025 || x.lookedAt.stamp>20300410 || x.late.stamp>x.lookedAt.stamp ||
    x.fullPrincipalPaid.any (fun d => !d.valid || d.stamp>x.lookedAt.stamp) ||
    (x.canceledByAuditorOrCollector && !canCancel x) then
   throw "Verify documented statutory ground, principal payment, decision and distinct plan."
 return ⟨limitDay x.late x.reason,canCancel x,if x.canceledByAuditorOrCollector then 0 else x.charges,
         suspends x && x.eligibleExistingPlan==.redemption,suspends x && x.eligibleExistingPlan==.escape⟩
-- The plan columns are different legal effects on alternative qualifying plans.
def escapeDeadline (secured : Bool) (second : Secured.Moment) (mailed : Date) :=
 if secured then
    max (second.value-1) (Secured.Moment.mk (UnsecuredBooks.lastFollowing mailed) 1439).value
 else (Secured.Moment.mk second.day 0).value - 1
def escapePlan (amount down : Nat) (byTime allTaxesPaid : Bool) :=
 amount>50000 && 5*down≥amount && byTime && allTaxesPaid
def escapeMonth (fault : Bool) (balancesAtAdjustedMonthStarts : List Nat) :=
 if fault then 75*balancesAtAdjustedMonthStarts.sum else 0
theorem no_escape_interest_without_fault (b : List Nat) : escapeMonth false b=0 := rfl
def relief80 (due paid : Nat) : Bool := paid*5≥4*due
structure Construction where
 installmentDue : Date
 welfareFiled : Date
 annualProof214gAnd254 : Bool
 creditsReservationOrHousingAwardShown : Bool
 underConstruction2142 : Bool
 portionQualifiesAndAffordable : Bool
 ruledIneligible : Bool
 developedAsRequired : Bool
def welfare (x : Construction) :=
 let t := x.installmentDue.stamp
 x.annualProof214gAnd254 && x.creditsReservationOrHousingAwardShown &&
 x.underConstruction2142 && x.portionQualifiesAndAffordable && !x.ruledIneligible &&
 t≥20251210 && t≤20310410 && (x.developedAsRequired || t≤(months x.welfareFiled 48).stamp)
def installment : Article "CA:4837.5" :=
  ⟨onFacts (fun q : LocalEvent × Nat × Nat × Bool × Bool × Bool × List Nat =>
    let (event,totalTax,first,byTime,otherCurrent,fault,monthsBalances) := q
    (escapePlan totalTax first byTime otherCurrent,escapeMonth fault monthsBalances,10000,suspends event && (event.eligibleExistingPlan==Plan.escape)))⟩
def publicError : Article "CA:4985" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (satisfactoryOfficerProof,mistake,validPendingUnable,correctedPaidWithin30) := q
    satisfactoryOfficerProof && (mistake || (validPendingUnable && correctedPaidWithin30)))⟩
def welfareGuard : Article "CA:4985.05" :=
  ⟨onFacts (fun q : Construction × Bool =>
    let (eligible,routine) := q
    (welfare eligible,welfare eligible && !routine))⟩
def largeCharter : Article "CA:4985.1" :=
  ⟨onFacts (fun q : Bool × Nat × Bool × Bool =>
    let (chartered,population,resolution,auditorApproval) := q
    chartered && population>1300000 && resolution && auditorApproval)⟩
def discretionary : Article "CA:4985.2" :=
  ⟨onFacts relief⟩
def formal : Article "CA:4985.3" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (qualified16461AppealLocalAuthorization,due,paidWithin60Notice) := q
    qualified16461AppealLocalAuthorization && relief80 due paidWithin60Notice)⟩
def informal : Article "CA:4985.5" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (qualifies51a2And16461LocalAuthorization,due,paidWithin30Filing) := q
    qualifies51a2And16461LocalAuthorization && relief80 due paidWithin30Filing)⟩
end TaxLaw.RollRepair
