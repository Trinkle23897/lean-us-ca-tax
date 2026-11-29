import TaxLaw.NewJobs

namespace TaxLaw.Incentives
open SourceReading Lean
open California (Date)

inductive Venue where
  | income | sales (activePermitAtElection : Bool)
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Time of application and comparisons under the appropriate branch
    of (b)(3) are verified externally. FT averages in thousandths. -/
structure MainStreet where
  venue : Venue
  dec2020HeadCount : Nat
  baseGross : Nat
  comparisonGross : Nat
  combinedReportRequiredOrAuthorized : Bool
  aprJun20 : Nat
  jul20Jun21 : Nat
  aprJun21 : Nat
  formerAllocationOrReservation : Nat
  remainingPoolWhenProcessed : Nat
  receivedCorrect2021Reservation : Bool
  alreadyClaimed : Nat
  currentIncomeCapacity : Nat
  currentQualifiedSalesTax : Nat
  salesReturnDue : Date
  salesReturnFiled : Date
  verifiedGroupDateElectionsEarliestUseAndAverages : Bool
  deriving Repr, ToJson, FromJson

def qualifiedSmall (x : MainStreet) :=
  !x.combinedReportRequiredOrAuthorized && x.dec2020HeadCount ≤ 500 && 0 < x.baseGross &&
    5*x.comparisonGross ≤ 4*x.baseGross && x.venue != .sales false

def reservation2021 (q : MainStreet) :=
  let increase := min q.jul20Jun21 q.aprJun21-q.aprJun20
  min q.remainingPoolWhenProcessed (min 150000 increase-q.formerAllocationOrReservation)

def award2021 (q : MainStreet) :=
  if qualifiedSmall q && q.receivedCorrect2021Reservation then reservation2021 q else 0

def incomeAward (q : MainStreet) :=
  let n := if q.venue == .income then award2021 q else 0
  grant n (some 5) n

def actual2021 (q : MainStreet) :=
  q.verifiedGroupDateElectionsEarliestUseAndAverages && q.salesReturnDue.valid && q.salesReturnFiled.valid &&
    q.alreadyClaimed ≤ award2021 q

/-- 2025 calendar income return or a sales tax carry period after
    the first allowed period. Sales expiration tests *both* dates. -/
structure Balance where
  award : Nat
  starting : Nat
  incomeUsed : Nat
  salesUsed : Nat
  retained : Nat
  forfeitedWithoutInterest : Nat
  deriving DecidableEq, Repr, ToJson

def useMain (x : MainStreet) :=
  let issued := award2021 x
  let n := issued-x.alreadyClaimed
  match x.venue with
  | .income =>
    let a := min n x.currentIncomeCapacity
    Balance.mk issued n a 0 (n-a) 0
  | .sales _ =>
    if x.salesReturnDue.stamp > 20270430 || x.salesReturnFiled.stamp > 20270430 then
      Balance.mk issued n 0 0 0 n
    else
      let a := min n x.currentQualifiedSalesTax
      Balance.mk issued n 0 a (n-a) 0

def oldSmall : Article "CA:17053.71" := ⟨direct actual2021 incomeAward⟩
def oldFirm : Article "CA:23628" := ⟨oldSmall.rule⟩
def deptReservation : Article "CA:6902.10" :=
  ⟨direct (fun x => x.verifiedGroupDateElectionsEarliestUseAndAverages && qualifiedSmall x)
    (fun x => (reservation2021 x,30,"noticeNotEligibility"))⟩
def salesUse : Article "CA:6902.9" :=
  ⟨direct (fun s => actual2021 s && s.venue == .sales true &&
    s.salesReturnDue.stamp ≥ 20220430) useMain⟩

theorem one_venue (x : MainStreet) :
    let b := useMain x
    b.salesUsed*b.incomeUsed = 0 ∧ b.starting = b.salesUsed+b.incomeUsed+b.retained+b.forfeitedWithoutInterest := by
  unfold useMain
  cases x.venue <;> dsimp <;> (try split) <;> simp <;> omega

def mainStreet (q : MainStreet) : Except String Balance := do
  if !actual2021 q || (q.venue != .income && q.salesReturnDue.stamp ≤ 20220430) then
    throw "Verify reservation history, prior deduction, sales election and carry periods"
  return useMain q

def smallCarry (sales : Bool) (late := false) : MainStreet :=
  let d := Date.mk 2027 4 30
  ⟨if sales then .sales true else .income,80,1000000,800000,false,30000,42500,55000,
   2000,25000,true,6000,2000,4500,d,if late then ⟨2027,5,1⟩ else d,true⟩

structure StateContract where
  yr : Nat
  coveredBidReducedDocumentedTimelyNoDoubleClaim : Bool
  /-- Verified direct costs of full-time California employees at
      least 80 percent directly related to the specified contract. -/
  directLabor : Nat
  allocatedByFTBWithTiesAnd1100FTE : Nat

def bidLimit (year : Nat) :=
  if year < 2021 then 25000000 else if year < 2026 then 28000000 else 31000000
def contractLabor : Article "CA:23636" :=
  ⟨direct (fun q : StateContract => 2016 ≤ q.yr && q.yr < 2031 &&
      q.coveredBidReducedDocumentedTimelyNoDoubleClaim && q.allocatedByFTBWithTiesAnd1100FTE ≤ bidLimit q.yr)
    (fun q => grant (min q.allocatedByFTBWithTiesAnd1100FTE (DRD.ratio 7 40 q.directLabor)) (some 8))⟩

structure Agreement where
  approvedCurrentWritten : Bool
  fiscalPool : Nat
  taxpayerAllocation : Nat
  earnedUponMilestones : Nat
  smallUnderNEC : Bool
  ftbRequestsReview : Bool
  committeeApprovedRecapture : Nat

def approvedAgreement (q : Agreement) :=
  q.approvedCurrentWritten && q.taxpayerAllocation*5 ≤ q.fiscalPool &&
    q.earnedUponMilestones ≤ q.taxpayerAllocation
def compete (q : Agreement) :=
  (grant q.earnedUponMilestones (some 6), !q.smallUnderNEC || q.ftbRequestsReview,
   q.committeeApprovedRecapture, "assessAsMathError")
def competitions : Article "CA:17059.2" := ⟨direct approvedAgreement compete⟩
def competesC : Article "CA:23689" := ⟨competitions.rule⟩

structure Assign where
  earnedTaxYear : Date
  validOnFirstYearAfterCutoff : Bool
  combinedJune2008 : Bool
  combinedEndFirstAllowedYear : Bool
  combinedEndAssignmentYear : Bool
  affiliateOriginalUnassigned : Bool
  available : Nat
  face : Nat

def transferable (a : Assign) :=
  a.earnedTaxYear.valid && a.earnedTaxYear.stamp ≤ 20251231 &&
    a.combinedEndAssignmentYear && a.affiliateOriginalUnassigned && a.face ≤ a.available &&
    (if a.earnedTaxYear.stamp < 20080701 then a.validOnFirstYearAfterCutoff && a.combinedJune2008
     else a.combinedEndFirstAllowedYear)

def transfer (q : Assign) :=
  (q.available-q.face,q.face,
   "irrevocable, original duration, no retransfer, consideration neither included nor deducted, joint and several liability")

def affiliate : Article "CA:23663" := ⟨direct transferable transfer⟩

theorem no_duplicate (a : Assign) (h : transferable a) :
    (transfer a).1+(transfer a).2.1 = a.available := by
  simp only [transferable,Bool.and_eq_true,decide_eq_true_eq] at h
  dsimp [transfer]; omega

end TaxLaw.Incentives
