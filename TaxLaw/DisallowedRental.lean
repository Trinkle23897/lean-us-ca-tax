import TaxLaw.BusinessExpenses
import TaxLaw.Procedure
import TaxLaw.BusinessDays

namespace TaxLaw.Expense
open SourceReading California Lean

def companyReport : Article "CA:24447" := ⟨unreported.rule⟩
def barredItems : Article "CA:24421" := ⟨direct (fun _ : Nat × Nat => true)
  (fun x => x.1-x.2)⟩

inductive Fee where
  | abandonment51061 | abandonment51093 | recoupment51142 | unrelated
  deriving DecidableEq
def realFees := direct (fun v : Fee × Nat => v.1 != .unrelated) Prod.snd
def recoupment : Article "CA:17275" := ⟨realFees⟩
def corpRecoupment : Article "CA:24441" := ⟨realFees⟩

structure Crime where
  /-- Qualifying proceeding against taxpayer or predecessor on merits. -/
  priorFinalCaliforniaDetermination : Bool
  directlyFromSpecifiedIllegalActivities : Bool
  directlyPromotesOrConnected : Bool
  ordinaryDeductions : Nat
  costOfGoodsSold : Nat

def deniedCrime (x : Crime) :=
  if !x.priorFinalCaliforniaDetermination then 0
  else if x.directlyFromSpecifiedIllegalActivities then x.ordinaryDeductions+x.costOfGoodsSold
  else if x.directlyPromotesOrConnected then x.ordinaryDeductions else 0
theorem needs_judgment (x : Crime) (h : x.priorFinalCaliforniaDetermination = false) :
    deniedCrime x = 0 := by simp [deniedCrime,h]

def court : Article "CA:17282" := ⟨direct (fun _ => true) deniedCrime⟩
def companyCourt : Article "CA:24436.1" := ⟨court.rule⟩

/-- Start inclusive and release exclusive. Full calendar months of
    this return only. Unresolved proceedings are handled before proration. -/
def covered (start : Nat) (release : Option Date) (index : Nat) :=
  let d := Date.mk 2025 (index+1) 1
  let last := (Procedure.months d 1).stamp
  start ≤ civilDay d && (release.map (fun e => decide (last ≤ e.stamp))).getD true

structure Information where
  writtenFTBRequest : Date
  owner : Bool
  realProperty : Bool
  homeownerExemption : Bool
  assessedByCaliforniaCounty : Bool
  due : Date
  absentFalseMisleadingOrIncomplete : Bool
  ftbSatisfied : Option Date
  excusedForReasonableCauseWithoutWillfulNeglect : Bool
  deriving Repr, ToJson, FromJson

def required (v : Information) := !v.homeownerExemption && v.assessedByCaliforniaCounty

def noticeOK (v : Information) := v.writtenFTBRequest.valid && v.due.valid &&
  civilDay v.writtenFTBRequest + 60 ≤ civilDay v.due &&
  !v.ftbSatisfied.any (fun d => !d.valid || d.stamp < v.writtenFTBRequest.stamp)

def sanctioned (v : Information) := required v && v.owner && v.realProperty &&
  v.absentFalseMisleadingOrIncomplete && !v.excusedForReasonableCauseWithoutWillfulNeglect

def omitted (v : Information) (month : Nat) :=
  sanctioned v && covered (civilDay v.due+60) v.ftbSatisfied month

theorem transferor (v : Information) (m : Nat) (t : v.owner = false) :
    omitted v m = false := by simp [omitted,sanctioned,t]

def requestOwner : Article "CA:18642" := ⟨direct noticeOK (fun x =>
  (required x,required x && x.absentFalseMisleadingOrIncomplete &&
    !x.excusedForReasonableCauseWithoutWillfulNeglect,sanctioned x))⟩

def eachMonth (test : Nat → Bool) := ((List.range 12).filter test).map (·+1)

def infoDisallow : Article "CA:17299.9" := ⟨direct noticeOK (fun x => eachMonth (omitted x))⟩
def companyViolation : Article "CA:24448" :=
  ⟨direct (fun x => noticeOK x && !x.excusedForReasonableCauseWithoutWillfulNeglect)
    (fun x => eachMonth (omitted x))⟩

inductive Kind where
  | occupiedRentalViolation
  | vacant (days : Nat) (seriousHealthSafetyThreat lenderException : Bool)
  | employeeHousingExpired
  | other
  deriving Repr, ToJson, FromJson

inductive Appeal where
  | deadlinePassed | upheld | reversed | pending
  deriving DecidableEq, Repr, ToJson, FromJson

structure Housing where
  agencyFindings : Kind
  sixMonthsAndNoticeDeadlinePassedOrNoGoodFaithEffort : Bool
  solelyChangedStandardNoSubstantialDanger : Bool
  solelyNaturalDisasterNoMoreThanThreeYears : Bool
  financedRepairsStarted : Bool
  qualifiesForGeographicFinancingRefusal : Bool
  noncomplianceNotice : Date
  appeal : Appeal
  agencyCertifiedCompliance : Option Date
  deriving Repr, ToJson, FromJson

def substandard (v : Housing) :=
  !v.solelyChangedStandardNoSubstantialDanger &&
  match v.agencyFindings with
  | .occupiedRentalViolation => v.sixMonthsAndNoticeDeadlinePassedOrNoGoodFaithEffort
  | .vacant n threat exempt => n ≥ 90 && threat && !exempt &&
      v.sixMonthsAndNoticeDeadlinePassedOrNoGoodFaithEffort
  | .employeeHousingExpired => true
  | .other => false

def noForward (v : Housing) := v.solelyNaturalDisasterNoMoreThanThreeYears ||
  v.financedRepairsStarted || v.qualifiesForGeographicFinancingRefusal

def notifyFTB (v : Housing) := substandard v && !noForward v &&
  (v.appeal == .deadlinePassed || v.appeal == .upheld)

theorem notice_hold (v : Housing) (h : v.financedRepairsStarted = true) :
    notifyFTB v = false := by simp [notifyFTB,noForward,h]

def violation (v : Housing) (month : Nat) :=
  notifyFTB v && covered (civilDay v.noncomplianceNotice) v.agencyCertifiedCompliance month

def housingOK (v : Housing) := v.noncomplianceNotice.valid &&
  !v.agencyCertifiedCompliance.any (fun d => !d.valid || d.stamp < v.noncomplianceNotice.stamp)

def unresolved (v : Housing) := substandard v && (noForward v || v.appeal == .pending)
def housing : Article "CA:17274" := ⟨direct housingOK (fun x =>
  (notifyFTB x,if unresolved x then none else some (eachMonth (violation x))))⟩
def companyHousing : Article "CA:24436.5" := ⟨housing.rule⟩

structure Rent where
  information : Option Information
  citation : Option Housing
  interestTaxDepreciationAmortization : Nat
  corporation : Bool
  californiaAndNoticeAndOwnershipAndPeriodConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure Result where
  informationMonths : List Nat
  citationMonths : List Nat
  restrictedMonths : List Nat
  denied : Nat
  remaining : Nat
  deriving Repr, DecidableEq, ToJson

def affected (a b : Nat → Bool) := eachMonth (fun i => a i || b i)
theorem overlap (p : Nat → Bool) : affected p p = eachMonth p := by simp [affected]

def rentalBar (x : Rent) : Except String Result := do
  if !x.californiaAndNoticeAndOwnershipAndPeriodConfirmed ||
      x.information.any (fun v => !noticeOK v ||
        (x.corporation && v.excusedForReasonableCauseWithoutWillfulNeglect)) ||
      x.citation.any (fun v => !housingOK v || unresolved v) then
    throw "Review cited property, effective notices, exceptions, final appeal or period"
  let a := fun m => x.information.any (fun y => omitted y m)
  let b := fun m => x.citation.any (fun y => violation y m)
  let months := affected a b
  let e := x.interestTaxDepreciationAmortization
  let denied := min e ((e*months.length+6)/12)
  return ⟨eachMonth a,eachMonth b,months,denied,e-denied⟩

def dwelling (days : Nat) : Rent :=
  ⟨some ⟨⟨2024,11,1⟩,true,true,false,true,⟨2025,1,10⟩,true,some ⟨2025,7,1⟩,false⟩,
   some ⟨.vacant days true false,true,false,false,false,false,⟨2025,5,2⟩,.upheld,
     some ⟨2025,9,1⟩⟩,12000,false,true⟩

end TaxLaw.Expense
