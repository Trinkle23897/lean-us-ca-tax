import TaxLaw.CarrierReview
namespace TaxLaw.Insurers
open Lean SourceReading
open California (Date)

structure ExamResult where
  originalLastDay : Option Date
  timelyService : Bool
  writtenPetitionTimely : Bool
  oralHearingRequired : Bool
  additionalClaimBlocked : Bool
  finalAndPayableDaysFromNotice : Option Nat
  principalIfFinalCents : Option Nat
  absentReturnCents : Nat
  disregardCents : Nat
  fraudCents : Nat
  deriving Repr, DecidableEq, ToJson

def datesSane (p : ReviewCase) :=
  (p.actualFiled.isSome == p.proposed.filedReturn) && p.noticeMailedOrDelivered.valid &&
    !p.actualFiled.any (fun d => !d.valid || p.noticeMailedOrDelivered.stamp < d.stamp) &&
    p.extensionsInOrderAgreedAndEndExclusive.all (fun w => w.1.valid && w.2.valid &&
      w.1.stamp < w.2.stamp && w.1.stamp ≤ p.noticeMailedOrDelivered.stamp) &&
    (p.extensionsInOrderAgreedAndEndExclusive.zip p.extensionsInOrderAgreedAndEndExclusive.tail).all
      (fun r => r.1.1.stamp ≤ r.2.1.stamp)

def assess (p : ReviewCase) : Except String ExamResult := do
  if !mustAssess p.proposed || !p.serviceStandingReliefAndNoTollingChecked || !datesSane p ||
    (p.filedDaysAfter.isSome && !p.validWrittenPetitionWithGroundsCorrectionAndCopy) ||
    (p.fraudAnyPortion && p.actualFiled.isNone) then
    throw "Establish the commissioner proposal, serving authority, dates and procedural compliance. Resolve any defective filing or joint fraud and no-return question separately."
  let clock := statutoryLimit 2025 p.marine p.actualFiled p.fraudAnyPortion false
  if !served p then return ⟨clock,false,false,false,false,none,none,0,0,0⟩
  let timely := petitioned p
  let hearing := timely && p.requestedOralAtFiling
  if (timely && p.decisionServiceDaysAfter.any (· < p.filedDaysAfter.getD 0)) ||
    (hearing && p.decisionServiceDaysAfter.any (fun d =>
        p.hearingNoticeDays < 20 || d < p.filedDaysAfter.getD 0 + p.hearingNoticeDays)) then
    throw "Verify hearing notice of at least 20 days and service of the later decision."
  let old := (proposal p.proposed).getD 0
  let amount := newAmount old p
  let due := dueOffset p
  return ⟨clock,true,timely,hearing,p.revisedBeforeFinal.any (· > amount),due,
     due.map (fun _ => amount),noReturnCents amount p,neglectCents amount p,fraudCents amount p⟩

def hearingDemo (days : Nat) (claim := false) : ReviewCase :=
  ⟨⟨true,true,1000000,1500000,false,false,false,true⟩,false,some ⟨2026,3,30⟩,false,true,false,[],
   ⟨2028,10,2⟩,true,false,some days,true,true,20,claim,if days ≤ 30 then some 640000 else none,
   if days ≤ 30 then some 75 else none,true⟩
def limitationDemo (marine writtenConsent noReturn : Bool) : ReviewCase :=
  let x := hearingDemo 30
  let waivers := if writtenConsent then [((⟨2030,4,1⟩ : Date),(⟨2030,7,1⟩ : Date))] else []
  {x with
    proposed := {x.proposed with filedReturn := !noReturn, commissionerChoseEstimate := noReturn},
    actualFiled := if noReturn then none else x.actualFiled,
    negligentOrIntentionalDisregardWithoutFraudOnAPortion := false,
    marine := marine, noticeMailedOrDelivered := ⟨2030,4,2⟩, extensionsInOrderAgreedAndEndExclusive := waivers,
    filedDaysAfter := none, revisedBeforeFinal := none, decisionServiceDaysAfter := none}

structure Debt where
  interest : Nat
  penalties : Nat
  tax : Nat
  deriving Repr, DecidableEq, ToJson, FromJson
def totalDebt (d : Debt) := d.interest+d.penalties+d.tax
def delinquencies (p : Debt) (payment : Nat) : Debt :=
  ⟨p.interest-payment,p.penalties-(payment-p.interest), p.tax-(payment-p.interest-p.penalties)⟩
def priority : Article "CA:12636.5" :=
  ⟨direct (fun _ => true) (fun p : Debt × Nat => delinquencies p.1 p.2)⟩

theorem interest_first (d : Debt) (x : Nat) :
    (x ≤ d.interest → (delinquencies d x).penalties = d.penalties) ∧
    (x ≤ d.interest+d.penalties → (delinquencies d x).tax = d.tax) ∧
    totalDebt (delinquencies d x) = totalDebt d-x := by simp only [totalDebt,delinquencies]; omega
end TaxLaw.Insurers
