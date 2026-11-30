import TaxLaw.IncomeLimitationConsents
import TaxLaw.ChangeAcrossReturnYears
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive OverstatedItem where
  | incomeWithheld | estimatePaid | dependentCare17052x6 | otherCredit
  deriving Repr, DecidableEq, ToJson, FromJson
structure CreditAdjustment where
  part : Nat
  returnOrRefundClaimOn : Date
  kind : OverstatedItem
  refundableForYear : Bool
  claimedCents : Nat
  actuallyAllowableCents : Nat
  -- Three disjoint uses. Specify the allocation if only part was allowed.
  appliedAgainstTaxShownCents : Nat
  allowedAsCreditCents : Nat
  allowedAsRefundCents : Nat
  validPortionAllowedCents : Nat
  noticeMailed : Bool
  estimateUnder19025or19136 : Bool
  unpaidEstimateCents : Nat
  deriving Repr, ToJson, FromJson
def creditWithin19052 (q : CreditAdjustment) :=
  q.refundableForYear && (q.kind == .otherCredit ||
    (q.kind == .dependentCare17052x6 && q.part == 10 && q.returnOrRefundClaimOn.stamp ≥ 20010101))
def assessableItem (q : CreditAdjustment) :=
  (q.part == 10 || q.part == 11) &&
    (q.kind == .incomeWithheld || q.kind == .estimatePaid || creditWithin19052 q)
def totalAllowed (q : CreditAdjustment) :=
  q.appliedAgainstTaxShownCents + q.allowedAsCreditCents + q.allowedAsRefundCents
def excessAllowed (q : CreditAdjustment) := totalAllowed q - q.validPortionAllowedCents
def overstatementCap (q : CreditAdjustment) : Option Nat :=
  if !assessableItem q then some 0
  else if q.returnOrRefundClaimOn.valid && totalAllowed q ≤ q.claimedCents &&
    q.validPortionAllowedCents ≤ min q.actuallyAllowableCents (totalAllowed q) &&
    excessAllowed q ≤ q.claimedCents-q.actuallyAllowableCents then some (excessAllowed q)
  else none
theorem assessment_capped_by_overstatement (q : CreditAdjustment) (n : Nat)
    (h : overstatementCap q = some n) :
    n ≤ q.claimedCents-q.actuallyAllowableCents ∧ n ≤ totalAllowed q := by
  unfold overstatementCap at h
  split at h
  · simp_all
    omega
  · split at h <;> simp_all [excessAllowed] <;> omega
def overstatementRow (q : CreditAdjustment) :=
  let cap := overstatementCap q
  let actual := cap.getD 0
  [clause (actual > 0) False (Effect.instruction "Assess only the overstated amount actually allowed, following the §19051 mathematical error procedure."),
   clause (assessableItem q && cap.isSome) False (.cents actual),
   clause (actual > 0 && q.noticeMailed) False
     (.instruction "The math-error notice is outside deficiency protest or appeal. Assess and collect the erroneous omission in the deficiency manner."),
   clause cap.isNone False (.review "Reconcile the overstatement, the amount actually allowed and its valid portion.")]
def unpaidEstimateRows (src : String) (q : CreditAdjustment) : Plan Effect :=
  ⟨src,[overstatementRow q,
    [clause (q.estimateUnder19025or19136 && q.unpaidEstimateCents > 0) False
      (.instruction "Do not assess this unpaid estimated tax itself."),
     clause (q.estimateUnder19025or19136 && q.unpaidEstimateCents > 0) False (.cents q.unpaidEstimateCents)]]⟩

structure AdjustedRefundClaim where
  adjustment : CreditAdjustment
  clock : IncomeClaimClock
  waivers : Option LimitationConsents
  relatedFinalCorrection : Option AdjustmentNotice
  claimantIsPartnership : Bool
  deriving Repr, ToJson, FromJson
def creditEndByConsent (q : AdjustedRefundClaim) (ordinary : Date) : Option Date := do
  let some proposed := q.waivers | return ordinary
  guard (proposed.claim.returnAccount.taxableYear == q.clock.returnAccount.taxableYear &&
    proposed.claim.returnAccount.part == q.adjustment.part)
  let current := {proposed with claim := q.clock}
  let consent ← resultOfConsents current
  if !(consent.qualifyingState19308 || consent.federalEnd19065.isSome) then return ordinary
  let next ← claimByAgreement current
  return Remedy.laterDate ordinary next
def adjustedRefundEnd (q : AdjustedRefundClaim) : Option Date := do
  let k := q.clock
  guard (creditWithin19052 q.adjustment && assessableItem q.adjustment &&
    k.returnAccount.part == q.adjustment.part && q.adjustment.returnOrRefundClaimOn.valid &&
    q.adjustment.returnOrRefundClaimOn.stamp ≤ k.eventDate.stamp)
  let first ← incomeOrdinaryEnd k
  -- Section 19307 is a deemed claim within the §19306 window.
  let next ← creditEndByConsent q first
  let some a := q.relatedFinalCorrection | return next
  guard (a.effective.valid && a.effective.stamp ≥ 20020101)
  if a.effective.stamp > k.eventDate.stamp then return next
  let part := a.event == .partnershipTax18622_5c1
  if !authorityChange a && !(part && q.claimantIsPartnership) then return next
  let toll := claimAnniversary k a.effective 24
  let endDay := claimantEnd {a with otherEnd19306or19307or19308 := next,taxpayer19316Period := some toll}
  withClosures endDay k.qualifyingClosures
def refundableAdjustmentRows (src : String) (q : AdjustedRefundClaim) : Plan Effect :=
  let covered := creditWithin19052 q.adjustment && assessableItem q.adjustment
  let limit := adjustedRefundEnd q
  let onTime := taxpayerClaimEvent q.clock && withinIncomeTerm q.clock limit
  ⟨src,[[clause covered False (.instruction "FTB may adjust these refundable credits following §19054. Claimants may file for the adjusted amount through the latest applicable §§19306–19308 or §19311 period."),
    clause limit.isSome False (.deadline (limit.getD q.clock.eventDate)),
    clause onTime False (.instruction "The claim is within the latest available period. Examine eligibility for the adjusted portion."),
    clause (covered && limit.isNone) False (.review "Check the year and dates of adjustment, payment, agreement and federal determination.")] ++
      (if covered then overstatementRow q.adjustment else [])]⟩
def overstatedAdvances : CreditAdjustment :=
  ⟨10,⟨2026,10,15⟩,.estimatePaid,false,80000,44000,30000,7000,33000,44000,true,true,36000⟩
def correctedCredit : AdjustedRefundClaim :=
  ⟨{overstatedAdvances with kind := .otherCredit,refundableForYear := true,unpaidEstimateCents := 0},
    {extendedClaimClock with paymentKind := .other,actualPayment := ⟨2026,10,15⟩},none,
    some {exampleCorrection with effective := ⟨2030,10,14⟩},false⟩
theorem only_excess_allowed_and_adjustment_extension :
    overstatementCap overstatedAdvances = some 26000 ∧
    overstatementCap {overstatedAdvances with validPortionAllowedCents := 0} = none ∧
    overstatementCap {overstatedAdvances with kind := .dependentCare17052x6} = some 0 ∧
    (adjustedRefundEnd correctedCredit).any (fun d => d.stamp ≥ 20321014) ∧
    adjustedRefundEnd {correctedCredit with relatedFinalCorrection := none} = some ⟨2030,10,20⟩ :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
