import TaxLaw.FuelReturns
namespace TaxLaw.ExciseAssessment
open SourceReading Procedure Merchants Lean
def overdueRate (days : Nat) :=
 if days = 0 then 0 else if days ≤ 30 then 10 else if days ≤ 60 then 25
 else if days ≤ 90 then 50 else 100
theorem arrears_grow (a b : Nat) (h : a ≤ b) : overdueRate a ≤ overdueRate b := by
 unfold overdueRate; grind
structure LateBill where
 amount : Nat
 days : Nat
 deriving Repr,ToJson,FromJson
structure Handling where
 generating : WasteFee
 delinquentInstallmentsExArticle2 : List LateBill
 annualDue : Nat
 previouslyRemitted : Nat
 returnDaysLate : Nat
 otherLawfulChargesExInterest : Nat
 deriving Repr,ToJson,FromJson
structure Combined where
 installmentPenalties : Nat
 lateReturn : Nat
 allowedUnder43155_01 : Nat
 separateAssessment : Exposure
 totalWithOtherExInterest : Nat
 deriving Repr,ToJson,DecidableEq
def graduated (a d : Nat) := (a*overdueRate d + 50)/100
def sumCharges (h : Handling) : Combined :=
 let prior := ((h.delinquentInstallmentsExArticle2).map (fun b => graduated b.amount b.days)).sum
 let filed := graduated (h.annualDue-h.previouslyRemitted) h.returnDaysLate
 let capped := min h.annualDue (prior+filed)
 let more := aggregate h.generating
 ⟨prior,filed,capped,more,capped+more.negligence+more.incorrectInformation+h.otherLawfulChargesExInterest⟩
theorem fee_ceiling (h : Handling) : (sumCharges h).allowedUnder43155_01 ≤ h.annualDue :=
 Nat.min_le_left _ _
theorem no_shared_ceiling (h : Handling) :
 (sumCharges h).totalWithOtherExInterest ≥ (aggregate h.generating).incorrectInformation := by
 simp only [sumCharges]; omega
def assessed (h : Handling) : Except String Combined :=
 if !h.generating.due.valid || !separate h.generating || h.annualDue < h.previouslyRemitted ||
    h.annualDue < (h.delinquentInstallmentsExArticle2.map LateBill.amount).sum ||
    (h.generating.facts.negligentOrDeliberateDisregard && proved h.generating.facts)
 then .error "Check all installments and whether separately assessed additions overlap."
 else .ok (sumCharges h)
def lateDays (days : Nat) (proven : Bool) : Handling :=
 ⟨reported true proven,[⟨60000,days+88⟩,⟨60000,days⟩],120000,0,days,0⟩
def splitYear (fiscalStart : Nat) :=
 let november : Date := ⟨fiscalStart,11,30⟩
 (november,if fiscalStart = 2023 then (⟨2024,2,28⟩ : Date) else monthEndAfter november 3)
def meetingDeadline (affected : Bool) (declaration expires action normal : Date) :=
 if affected && withinMonths declaration 12 action && action.stamp ≤ expires.stamp
 then some (months normal 3) else none
def handling_43155_01 : Article "CA:43155.01" :=
  ⟨onFacts assessed⟩
def otherHazard_43155 : Article "CA:43155" :=
  ⟨onFacts (fun q : WasteFee × Nat × Nat × Bool × Nat =>
    let (x,delinquentArticle1,previous,lateReturn,amountForEach) := q
    if separate x then none else some (min (penaltyTen amountForEach) (penaltyTen delinquentArticle1 + (if lateReturn then penaltyTen (amountForEach-previous) else 0))))⟩
def feb_43152_13 : Article "CA:43152.13" :=
  ⟨onFacts (fun year : Nat => monthEndAfter ⟨year,12,31⟩ 2)⟩
def feb_43152_9 : Article "CA:43152.9" :=
  ⟨feb_43152_13.rule⟩
def lead_43152_14 : Article "CA:43152.14" :=
  ⟨onFacts (fun year : Nat => California.Date.mk (year+1) 4 1)⟩
def consolidate_43152 : Article "CA:43152" :=
  ⟨onFacts (fun coveredFees : List Nat => (coveredFees.sum,"Annual consolidated statement. File return or documents with it."))⟩
def facilities_43152_6 : Article "CA:43152.6" :=
  ⟨onFacts (fun q : Nat × Option Date =>
    let (start,assessmentJ) := q
    if start<2022 then none else if start==2022 && assessmentJ.isSome then assessmentJ.map (fun d => (California.Statute.plusDays 30 d,none)) else some ((splitYear start).1,some (splitYear start).2))⟩
def installments_43152_7 : Article "CA:43152.7" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (wasteYear,total) := q
    (splitYear (wasteYear+1),total,"Two equal installments. Return with the second."))⟩
def operator_43152_8 : Article "CA:43152.8" :=
  ⟨onFacts (fun q : Option Date × Bool =>
    let (newStatus,changed) := q
    (newStatus.map (California.Statute.plusDays 30),changed))⟩
def closing_43160 : Article "CA:43160" :=
  ⟨onFacts (fun q : Bool × Date =>
    let (transferOrDiscontinuance,day) := q
    if transferOrDiscontinuance then some (quarterDue day) else none)⟩
def combined_45153 : Article "CA:45153" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (latePay,notExcludedDetermination,returnLate,payment,net) := q
    failureCombined (latePay && notExcludedDetermination) returnLate payment net)⟩
def combined_46154 : Article "CA:46154" :=
  ⟨combined_45153.rule⟩
def combined_50112 : Article "CA:50112" :=
  ⟨combined_45153.rule⟩
def combined_30281 : Article "CA:30281" :=
  ⟨combined_45153.rule⟩
def combined_8876 : Article "CA:8876" :=
  ⟨combined_45153.rule⟩
def combined_40101 : Article "CA:40101" :=
  ⟨combined_45153.rule⟩
def combined_41095 : Article "CA:41095" :=
  ⟨combined_45153.rule⟩
def combined_55042 : Article "CA:55042" :=
  ⟨combined_45153.rule⟩
def quarterly_50109 : Article "CA:50109" :=
  ⟨onFacts (fun quarterEnd : Date => following quarterEnd 25)⟩
def quarterly_45151 : Article "CA:45151" :=
  ⟨quarterly_50109.rule⟩
def emergency_45152_5 : Article "CA:45152.5" :=
  ⟨onFacts (fun q : Bool × Date × Date × Date × Date =>
    let (area,issued,expires,action,ordinary) := q
    meetingDeadline area issued expires action ordinary)⟩
def oilPeriod_46151 : Article "CA:46151" :=
  ⟨onFacts (fun periodEnd : Date => (following periodEnd 25, California.Date.mk (periodEnd.year+1) 2 1))⟩
def alternatives_46152 : Article "CA:46152" :=
  ⟨onFacts (fun q : Bool × Option Date =>
    let (necessary,otherPeriod) := q
    if necessary then otherPeriod else none)⟩
def alternatives_50110 : Article "CA:50110" :=
  ⟨alternatives_46152.rule⟩
def oilReport_46154_1 : Article "CA:46154.1" :=
  ⟨onFacts (fun late : Bool => if late then 50000 else 0)⟩
def authenticate_55040 : Article "CA:55040" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (formApproved,methodAllowed) := q
    formApproved && methodAllowed)⟩
end TaxLaw.ExciseAssessment
