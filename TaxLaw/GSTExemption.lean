import TaxLaw.Generations
import TaxLaw.Wealth

namespace TaxLaw.GST
open SourceReading
/-! §§2631–2632. The GST cap is the BASIC exclusion. There is no
    increase for unused spousal estate/gift exclusion (DSUE). -/

structure Election2631 where
  individualTransferorOfProperty : Bool
  byTransferorOrExecutor : Bool
  earlierValidAllocations : Nat
  availableEstateDSUE : Nat
  requested : Nat
  attemptsToRevoke : Bool

def available (prior : Nat) := Wealth.exclusion - prior

def power (x : Election2631) :=
  x.individualTransferorOfProperty && x.byTransferorOrExecutor

def validAllocation (x : Election2631) :=
  !x.attemptsToRevoke && x.requested ≤ available x.earlierValidAllocations

def elected (x : Election2631) := if power x && validAllocation x then some x.requested else none

theorem no_portability (x : Election2631) (dsue : Nat) :
    elected {x with availableEstateDSUE := dsue} = elected x ∧
    elected {x with attemptsToRevoke := true} = none := by
  refine ⟨rfl,?_⟩; simp [elected,validAllocation]

def exemption : Article "US:2631" :=
  ⟨checked power (fun x => !validAllocation x) (fun x => some x.requested)
     (fun _ => none) elected (by intro x h; unfold elected; grind)⟩

-- Aggregate rights for eligible NON-skip individuals. The monetary
-- tests concern corpus after disregarding §2503(b) withdrawal rights
-- up to their limit and assuming appointment powers are not exercised.
def countWithdrawal (withdrawable annualExclusion : Nat) := withdrawable - annualExclusion

structure Trust where
  possibleGST : Bool
  corpus : Nat
  mustPayOrWithdrawBefore46IncludingExpectedEvents : Nat
  amountToSurvivorsOfIdentifiedPersonOver10YearsOlder : Nat
  estateOrGeneralPowerIfDeathByEventIorII : Nat
  immediatelyInEstateOfNonSkipOtherThanTransferor : Bool
  charitableLeadAnnuityOr664Remainder : Bool
  deduction2522UnitrustAndNonSkipSurvivorPrincipal : Bool

def exceptTrust (t : Trust) :=
  4*t.mustPayOrWithdrawBefore46IncludingExpectedEvents > t.corpus ||
  4*t.amountToSurvivorsOfIdentifiedPersonOver10YearsOlder > t.corpus ||
  4*t.estateOrGeneralPowerIfDeathByEventIorII > t.corpus ||
  t.immediatelyInEstateOfNonSkipOtherThanTransferor || t.charitableLeadAnnuityOr664Remainder ||
  t.deduction2522UnitrustAndNonSkipSurvivorPrincipal

def gstTrust (t : Trust) := t.possibleGST && !exceptTrust t

theorem strict_quarter (t : Trust) (p : t.possibleGST)
    (other : 4*t.amountToSurvivorsOfIdentifiedPersonOver10YearsOlder ≤ t.corpus ∧
      4*t.estateOrGeneralPowerIfDeathByEventIorII ≤ t.corpus ∧
      t.immediatelyInEstateOfNonSkipOtherThanTransferor = false ∧
      t.charitableLeadAnnuityOr664Remainder = false ∧
      t.deduction2522UnitrustAndNonSkipSurvivorPrincipal = false) :
    gstTrust t = true ↔ 4*t.mustPayOrWithdrawBefore46IncludingExpectedEvents ≤ t.corpus := by
  unfold gstTrust exceptTrust; grind

inductive Choice where
  | none | declineDirect | declineIndirect | declineCoveredTransfersToThisTrust | electGSTTrustForThisTransfer
  deriving DecidableEq

def operative (c : Choice) (prescribedDirectManner timelyGiftEffectiveYear prescribedLater : Bool) :=
  match c with
  | .none => true
  | .declineDirect => prescribedDirectManner
  | .declineIndirect => timelyGiftEffectiveYear || prescribedLater
  | _ => timelyGiftEffectiveYear

structure Lifetime where
  isDirectSkip : Bool
  taxableUnder12 : Bool
  toTrust : Option Trust
  choice : Choice
  validDirectManner : Bool
  timelyFiledForEffectiveYear : Bool
  laterPermittedForIndirect : Bool
  transferDayAndValue : Nat × Nat
  inclusionPeriodEnds : Option (Nat × Nat)
  unallocatedBeforeEvent : Nat
  -- §2632(c)(2)(B). Direct skips during the rest of this same
  -- calendar year preempt indirect skips, without double-counting
  -- allocations already subtracted in unallocatedBeforeEvent.
  additionalDirectThisYear : Nat
  neededForZero : Nat

def indirect (x : Lifetime) :=
  !x.isDirectSkip && x.taxableUnder12 && x.toTrust.any
    (fun t => gstTrust t || x.choice == .electGSTTrustForThisTransfer)

def initial (x : Lifetime) :=
  if x.isDirectSkip then x.unallocatedBeforeEvent else x.unallocatedBeforeEvent - x.additionalDirectThisYear

def applicable (x : Lifetime) :=
  if x.isDirectSkip then x.choice != .declineDirect
  else indirect x && x.choice != .declineIndirect && x.choice != .declineCoveredTransfersToThisTrust

def automatic (on : Bool) (unused needed : Nat) := if on then min unused needed else 0

def deemed (x : Lifetime) : Option ((Nat × Nat) × Nat) :=
  if !operative x.choice x.validDirectManner x.timelyFiledForEffectiveYear x.laterPermittedForIndirect then none
  else
    let dated := x.inclusionPeriodEnds.getD x.transferDayAndValue
    some (dated,automatic (applicable x) (initial x) x.neededForZero)

theorem deemed_ceiling (x : Lifetime) (dateValue : Nat × Nat) (a : Nat)
    (ok : deemed x = some (dateValue,a)) :
    a ≤ x.neededForZero ∧ a ≤ x.unallocatedBeforeEvent ∧
      (x.isDirectSkip = false → a ≤ x.unallocatedBeforeEvent - x.additionalDirectThisYear) := by
  unfold deemed automatic initial at ok; grind

-- §2632(d). Retroactive allocations must be chronological. Only
-- a timely death-year return has the three special timing effects.
structure Retro where
  currentOrPossibleFutureInterest : Bool
  nonSkip : Bool
  descendsFromGrandparentOfTransferorOrSpouseOrFormer : Bool
  belowTransferor : Bool
  predeceasedTransferor : Bool
  transfersInChronologicalOrder : List Nat
  timelyUnder6075bForYearOfDeath : Bool
  unusedImmediatelyBeforeDeath : Nat
  unusedForOrdinaryLateRule : Nat

def canRetro (r : Retro) :=
  r.currentOrPossibleFutureInterest && r.nonSkip &&
  r.descendsFromGrandparentOfTransferorOrSpouseOrFormer && r.belowTransferor && r.predeceasedTransferor

def chronological (left : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => let v := min left x; v :: chronological (left-v) xs

theorem unspent_bound (left : Nat) (xs : List Nat) :
    (chronological left xs).sum = min left xs.sum := by
  induction xs generalizing left with
  | nil => simp [chronological]
  | cons x xs ih => simp only [chronological,List.sum_cons,ih]; omega

def retroactive (r : Retro) : Option (Bool × List Nat) :=
  if canRetro r then
    let special := r.timelyUnder6075bForYearOfDeath
    let bank := if special then r.unusedImmediatelyBeforeDeath else r.unusedForOrdinaryLateRule
    -- When true, use values at the original gifts, allocation
    -- effective immediately before the intervening death.
    some (special,chronological bank r.transfersInChronologicalOrder)
  else none

-- At death, allocate pro rata over the non-exempt portions of (1)
-- direct skips and (2) eligible trusts. Use exact weights in
-- thousandths of dollars. Shares below are numerators / denominator.
structure Weight where
  valueAtAllocation : Nat
  inclusionThousandths : Nat

def nonExempt (w : Weight) := w.valueAtAllocation * min 1000 w.inclusionThousandths

structure Prorata where
  milliDollarsUsed : Nat
  denominator : Nat
  numerators : List Nat

def allocate (bank : Nat) (weights : List Nat) : Prorata :=
  let used := min bank weights.sum
  ⟨used, max 1 weights.sum, weights.map (· * used)⟩

theorem add_up (xs : List Nat) (n : Nat) : (xs.map (· * n)).sum = xs.sum*n := by
  induction xs <;> simp_all [Nat.add_mul]

theorem proportional (bank : Nat) (weights : List Nat) :
    let r := allocate bank weights
    r.numerators.sum = r.denominator*r.milliDollarsUsed := by
  simp only [allocate,add_up]
  by_cases h : weights.sum = 0
  · simp [h]
  · rw [Nat.max_eq_right (by omega : 1 ≤ weights.sum)]

def atDeath (unused : Nat) (directSkips trusts : List Weight) :=
  let cap := 1000*unused
  let a := allocate cap (directSkips.map nonExempt)
  let b := allocate (cap - a.milliDollarsUsed) (trusts.map nonExempt)
  (a,b)

theorem priority_at_death (n : Nat) (directSkips trusts : List Weight) :
    let x := atDeath n directSkips trusts
    x.1.milliDollarsUsed+x.2.milliDollarsUsed ≤ 1000*n ∧
    (x.2.milliDollarsUsed > 0 → x.1.milliDollarsUsed = (directSkips.map nonExempt).sum) := by
  simp only [atDeath,allocate]; omega

inductive Allocation where
  | manual (date extendedEstateFilingLimit : Nat) (prescribedManner : Bool)
  | living (x : Lifetime)
  | retro (x : Retro)
  | defaultAfterAllocationDeadline (unused : Nat) (atDeath possibleLaterDistributionsOrTerminations : List Weight)

inductive Permission where
  | secretaryPrescribesAndAllowedRegardlessOfReturnRequirement (allowed : Bool)
  | deemedEvent (decision : Option ((Nat × Nat) × Nat))
  | priorTransfers (decision : Option (Bool × List Nat))
  | allocatedAtDeath (weights : Prorata × Prorata)

def allocateUnder : Allocation → Permission
  | .manual on due formal => .secretaryPrescribesAndAllowedRegardlessOfReturnRequirement (formal && on ≤ due)
  | .living x => .deemedEvent (deemed x)
  | .retro x => .priorTransfers (retroactive x)
  | .defaultAfterAllocationDeadline n a b => .allocatedAtDeath (atDeath n a b)

def allocations : Article "US:2632" := ⟨direct (fun _ => true) allocateUnder⟩

end TaxLaw.GST
