import TaxLaw.ExcisePaymentPlan
import TaxLaw.ReleasingStateLevies

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- The threshold uses the unrounded value. Compare and round separately.
structure RecoveryIndex where
  fiscalYearEnding : Nat
  currentLimitDollars : Nat
  recentDIRIndex : Nat
  precedingDIRIndex : Nat
  deriving Repr, ToJson, FromJson
def indexReady (i : RecoveryIndex) :=
  i.currentLimitDollars ≥ 2300 && i.currentLimitDollars % 100 == 0 &&
    i.recentDIRIndex > 0 && i.precedingDIRIndex > 0 && i.fiscalYearEnding ≥ 2016
def unroundedRecoveryCents (i : RecoveryIndex) :=
  100 * i.currentLimitDollars * i.recentDIRIndex / i.precedingDIRIndex
def monthlyThreshold (i : RecoveryIndex) := 100 * (max 2300 i.currentLimitDollars + 100)
def nextRecoveryLimit (i : RecoveryIndex) :=
  ReturnsAndCollectionLaw.operateNewCap (unroundedRecoveryCents i) i.currentLimitDollars
theorem below_threshold_stays_at_current (i : RecoveryIndex) (h : indexReady i)
    (small : unroundedRecoveryCents i < monthlyThreshold i) :
    nextRecoveryLimit i = i.currentLimitDollars := by
  unfold nextRecoveryLimit
  rw [ReturnsAndCollectionLaw.trigger_before_rounding _ _ small]
  have base : 2300 ≤ i.currentLimitDollars := by simp [indexReady] at h; grind
  exact Nat.max_eq_right base

inductive Threatened where
  | payer | spouseAndDependents | spouseOnly | dependentOnly | otherFamily | noFinding
  deriving Repr, DecidableEq, ToJson, FromJson
def protectedPerson (src : String) (w : Threatened) : Option Bool :=
  match w with
  | .noFinding => some false
  | .otherFamily => some (src != "46623" && src != "60632")
  | .spouseOnly | .dependentOnly => if src == "46623" then none else some true
  | _ => some true

structure LevyRelease where
  levyOrWithholdUnderPart : Bool
  propertySeized : Bool
  jeopardySeizure : Bool
  collectionNoLongerInJeopardy : Bool
  saleCostCents : Nat
  liabilityCents : Nat
  advocateHealthOrWelfareFinding : Threatened
  receipt : Option Date
  fundsReceivedCents : Nat
  proposedOrder : Date
  sameMonthlyPeriodPriorReturnsCents : Nat
  index : RecoveryIndex
  writtenExemptionNotice : Bool
  deriving Repr, ToJson, FromJson
def directRelease (l : LevyRelease) :=
  l.levyOrWithholdUnderPart && !l.jeopardySeizure && l.liabilityCents < l.saleCostCents
def saleBlocked (l : LevyRelease) :=
  l.propertySeized && !l.jeopardySeizure && !l.writtenExemptionNotice
def fiscalEnd (d : Date) := if d.month < 7 then d.year else d.year + 1
def operativeMonthlyLimit (l : LevyRelease) : Option Nat := do
  guard l.proposedOrder.valid
  let y := fiscalEnd l.proposedOrder
  let i := l.index
  if y ≤ 2016 then return 230000
  if i.fiscalYearEnding == y && i.currentLimitDollars ≥ 2300 && i.currentLimitDollars % 100 == 0 then
    return i.currentLimitDollars * 100
  guard (indexReady i && i.fiscalYearEnding + 1 == y)
  return nextRecoveryLimit i * 100
def welfareRefund (src : String) (l : LevyRelease) : Option Nat := do
  let safe := !l.jeopardySeizure || l.collectionNoLongerInJeopardy
  if src == "8272" || !l.levyOrWithholdUnderPart || !safe || l.fundsReceivedCents == 0 then return 0
  let protectedWelfare ← protectedPerson src l.advocateHealthOrWelfareFinding
  if !protectedWelfare then return 0
  let day ← l.receipt
  guard (day.valid && l.proposedOrder.valid && day.stamp ≤ l.proposedOrder.stamp)
  let cap ← operativeMonthlyLimit l
  return TraderRights.maxRefund
    ⟨l.jeopardySeizure,l.liabilityCents,l.saleCostCents,true,l.collectionNoLongerInJeopardy,
     l.fundsReceivedCents,civilDay l.proposedOrder - civilDay day,cap,
     l.sameMonthlyPeriodPriorReturnsCents,l.writtenExemptionNotice⟩
def welfareExample : LevyRelease :=
  ⟨true,true,true,true,1000,800,.payer,some ⟨2025,4,2⟩,430000,⟨2025,7,1⟩,225000,
    ⟨2025,2300,24,23⟩,false⟩
theorem july_and_day_ninety :
    let l := welfareExample
    operativeMonthlyLimit {l with proposedOrder := ⟨2025,6,30⟩} = some 230000 ∧
    welfareRefund "41172" l = some 15000 ∧
    welfareRefund "41172" {l with proposedOrder := ⟨2025,7,2⟩} = some 0 ∧
    welfareRefund "41172" {l with collectionNoLongerInJeopardy := false} = some 0 ∧
    welfareRefund "8272" l = some 0 := by decide +kernel
theorem welfare_scope_varies :
    protectedPerson "41172" .otherFamily = some true ∧
    protectedPerson "46623" .otherFamily = some false ∧
    protectedPerson "60632" .otherFamily = some false := by decide +kernel

def releaseRows (src agency : String) (l : LevyRelease) : Plan Effect :=
  let i := l.index
  let threatened := protectedPerson src l.advocateHealthOrWelfareFinding
  let returned := welfareRefund src l
  let canReturn := returned.any (· > 0)
  let ordinary := l.levyOrWithholdUnderPart && !l.jeopardySeizure
  let highCost := directRow (directRelease l) (agency ++ " shall release the levy or notice to withhold.")
  let sale := directRow (saleBlocked l) (agency ++ " must give written notice of CCP §703.010 ff. exemptions before sale.")
  let raise := indexReady i && monthlyThreshold i ≤ unroundedRecoveryCents i
  let advocate := [
    [clause (ordinary && threatened == some true) False
        (Effect.instruction "The Advocate may order release to protect health or welfare."),
     clause (ordinary && canReturn) False (.instruction "The Advocate may order funds returned, within the monthly ceiling."),
     clause (l.receipt.any Date.valid) False (.deadline (California.Statute.plusDays 90 (l.receipt.getD l.proposedOrder))),
     clause (returned.isNone || threatened.isNone) False (.review "Check receipt and order dates, fiscal amount and applicable spouse, dependent or family language.")],
    [clause canReturn False (.cents (returned.getD 0)),
     clause canReturn False (.instruction "Maximum after earlier returns to this payer in the same monthly period.")],
    directRow (l.jeopardySeizure && canReturn) "Advocate may order return of funds after ultimate collection ceases to be in jeopardy.",
    directRow (i.fiscalYearEnding ≥ 2016) (agency ++ " shall adjust the initial $2,300 limit annually."),
    [clause (i.fiscalYearEnding ≥ 2016) False (.deadline ⟨i.fiscalYearEnding,3,1⟩),
     clause (indexReady i) False (.instruction "Use most recent DIR CPI change and §17041(h)(2) inflation factor."),
     clause (i.fiscalYearEnding ≥ 2016 && !indexReady i) False (.review "Obtain the current limit and comparable DIR prices.")],
    [clause raise False (.deadline ⟨i.fiscalYearEnding,7,1⟩),
     clause (indexReady i) False (.cents (100 * nextRecoveryLimit i))],
    [clause (indexReady i) False (.cents (monthlyThreshold i))]]
  let exception := if src == "8272" then "Seizure on jeopardy assessment excluded."
    else "Jeopardy seizure excluded except for the return authorized by (b)(1)(C)."
  ⟨src,[highCost] ++ (if src == "8272" then [] else advocate) ++ [sale,directRow l.jeopardySeizure exception]⟩

end TaxLaw.StateProcedureLaw
