import TaxLaw.GSTExemption

namespace TaxLaw.GST
open SourceReading Lean

-- 26 CFR 26.2642-1. Round the applicable fraction, not its
-- complement. Exactly halfway goes UP. Zero denominator means
-- inclusion ratio zero. Calculations use integers throughout.
structure Fraction where
  exempt : Nat
  adjustedValue : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

def rounded (f : Fraction) : Nat :=
  if f.adjustedValue = 0 then 1000 else
    min 1000 ((2000*f.exempt+f.adjustedValue)/(2*f.adjustedValue))

def inclusion (f : Fraction) := 1000-rounded f

theorem ratio_bounds (f : Fraction) :
    inclusion f + rounded f = 1000 ∧ (f.adjustedValue = 0 → inclusion f = 0) := by
  unfold inclusion rounded; split <;> omega

theorem fully_allocated (n : Nat) : inclusion ⟨n,n⟩ = 0 := by
  by_cases h : n = 0
  · simp [h,inclusion,rounded]
  · have k : 1000 ≤ (2000*n+n)/(2*n) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    unfold inclusion rounded; simp [h,Nat.min_eq_left k]

structure Parcel where
  valueAtRequiredDate : Nat
  attributableDeathTaxesActuallyRecovered : Nat
  charitable2055or2522 : Nat

def denominator (p : Parcel) :=
  p.valueAtRequiredDate - p.attributableDeathTaxesActuallyRecovered - p.charitable2055or2522

-- Exact applicable fraction carried into a recomputation. A fresh
-- trust has zero previous value. Late supplemental allocation to
-- already transferred property uses no new value.
def recompute (newAllocated newAdjusted previousValue : Nat) (prior : Fraction) : Fraction :=
  let d := max 1 prior.adjustedValue
  let n := if prior.adjustedValue = 0 then d else min prior.exempt d
  ⟨d*newAllocated + previousValue*n, d*(previousValue+newAdjusted)⟩

structure NonTaxable where
  directSkip : Bool
  annualAfterGiftSplittingOr2503e : Nat
  toTrust : Bool
  soleBeneficiaryDisregardingPermittedSupport : Bool
  inBeneficiaryEstateIfTrustStillExists : Bool

def zeroPortion (p : NonTaxable) :=
  if p.directSkip && (!p.toTrust ||
    (p.soleBeneficiaryDisregardingPermittedSupport && p.inBeneficiaryEstateIfTrustStillExists))
  then p.annualAfterGiftSplittingOr2503e else 0

theorem trust_requires_both (q : NonTaxable) (trust : q.toTrust)
    (positive : 0 < zeroPortion q) :
    q.directSkip ∧ q.soleBeneficiaryDisregardingPermittedSupport ∧
      q.inBeneficiaryEstateIfTrustStillExists := by unfold zeroPortion at positive; grind

structure Severance where
  lawOrInstrumentPermits : Bool
  fractionalDivision : Bool
  sameAggregateSuccession : Bool
  divisions : Nat
  prior : Fraction
  designatedShareMatchesPriorFraction : Bool
  authorizedByOtherRegulation : Bool

def mixed (f : Fraction) := 0 < inclusion f && inclusion f < 1000

def splitQualified (s : Severance) :=
  s.lawOrInstrumentPermits && s.fractionalDivision && s.sameAggregateSuccession &&
  s.divisions ≥ 2 && (!mixed s.prior || (s.divisions == 2 && s.designatedShareMatchesPriorFraction))

inductive Division where
  | unqualified | separateReportedAsPrescribed | regulatorySeverance
  | separateExemptAndFull (first second : Nat)
  deriving DecidableEq

def splitAtAnyTime (s : Severance) :=
  if splitQualified s then
    if mixed s.prior then Division.separateExemptAndFull 0 1000 else .separateReportedAsPrescribed
  else if s.authorizedByOtherRegulation then .regulatorySeverance else .unqualified

theorem two_trusts (s : Severance) (m : mixed s.prior) (q : splitQualified s) :
    s.divisions = 2 ∧ s.designatedShareMatchesPriorFraction ∧
    splitAtAnyTime s = .separateExemptAndFull 0 1000 := by
  unfold splitAtAnyTime; unfold splitQualified at *; grind

-- An inclusion period does not arise solely by reason of §2035.
-- Inclusion of the spouse is subject to regulatory exceptions.
structure InclusionPeriod where
  includibleImmediatelyOtherThan2035 : Bool
  spouseIncludibleAndNotExcepted : Bool
  regulatoryException : Bool
  otherwiseEnds : Nat
  firstGST : Option Nat
  death : Option Nat

def exposed (i : InclusionPeriod) :=
  (i.includibleImmediatelyOtherThan2035 || i.spouseIncludibleAndNotExcepted) && !i.regulatoryException

def endDate (i : InclusionPeriod) :=
  min i.otherwiseEnds (min (i.firstGST.getD i.otherwiseEnds) (i.death.getD i.otherwiseEnds))

theorem period_ceiling (x : InclusionPeriod) (a : Nat)
    (limit : x.firstGST = some a ∨ x.death = some a) : endDate x ≤ a := by
  rcases limit with h|h <;> unfold endDate <;> simp [h] <;> omega

inductive ValueAt where
  | final12 | final11 | spouseEstate2044 | distribution | close | filed
  deriving DecidableEq

structure Dates where
  eventDay : Nat
  filedOn : Nat
  deathTransfer : Bool
  postDeathRequirementsMet : Bool
  spouseIsTransferorBy2044 : Bool
  lifetimeTimelyOrDeemed : Bool
  etip : Option InclusionPeriod
  includedAtDeathOtherThan2035 : Bool
  timelyOrDeemedAtClose : Bool

structure When where
  firstEffective : Nat
  valuation : ValueAt
  earliestSkipIfSubjectToPeriod : Option Nat
  regulatoryRecomputation : Bool

def dates (s : Dates) : When :=
  if s.spouseIsTransferorBy2044 then ⟨s.eventDay,.spouseEstate2044,none,false⟩
  else if s.deathTransfer then
    ⟨s.eventDay, if s.postDeathRequirementsMet then .final11 else .distribution,none,false⟩
  else match s.etip.filter exposed with
  | some e =>
    let k := endDate e
    let v := if s.includedAtDeathOtherThan2035 then .final11 else if s.timelyOrDeemedAtClose then .close else .filed
    ⟨if s.timelyOrDeemedAtClose then k else max s.filedOn k,v,some k,true⟩
  | none => if s.lifetimeTimelyOrDeemed then ⟨s.eventDay,.final12,none,false⟩
            else ⟨s.filedOn,.filed,none,false⟩

theorem blocked_until_close (s : Dates) (k : Nat)
    (deferred : (dates s).earliestSkipIfSubjectToPeriod = some k) :
    k ≤ (dates s).firstEffective := by unfold dates at *; grind

inductive Extension where
  | allocationB1Or2 | election2632b3OrC5 | other
  deriving DecidableEq

-- Timing relief requires a decision under regulations. Recognizing
-- demonstrated intent requires considering all relevant circumstances.
structure Relief where
  issue : Extension
  substantialComplianceAfterConsideringInstrumentAndOtherEvidence : Bool
  intendedLowestRatio : Bool
  requiredForZero : Nat
  unused : Nat

structure Discretion where
  requireProceduresIncludingEarlierTransfers : Bool
  assessAllEvidenceAsIfDeadlineNotStatutory : Bool
  statutoryAutomaticExtension : Bool
  deemedAllocation : Option Nat

def relief (r : Relief) : Discretion :=
  let ok := r.issue != .other
  ⟨ok,ok,false, if r.substantialComplianceAfterConsideringInstrumentAndOtherEvidence && r.intendedLowestRatio
      then some (min r.requiredForZero r.unused) else none⟩

inductive RatioCase where
  | standard (amountAllocated : Nat) (skipOrSourceTrustProperty : Parcel)
  | additional (allocation : Nat) (added : Parcel) (oldValue : Nat) (old : Fraction)
  | laterAllocationAfterPrevious (addedExemption currentValue : Nat) (prior : Fraction)
  | guaranteedCharitableAnnuityWith2055or2522Deduction
       (allocated accruedAtDeductionRateForActualTerm postAnnuityValue : Nat)
  | nontaxable (p : NonTaxable)
  | timing (d : Dates)
  | severance (d : Severance)
  | intent (r : Relief)

inductive RatioResult where
  | ratio (applicable : Fraction) (inclusionThousandths : Nat) (recomputeUnderRegulations : Bool)
  | zeroRatioAmount (v : Nat)
  | timeAndValue (d : When)
  | divisions (effect : Division)
  | discretion (effect : Discretion)

def fractionResult (x : Fraction) (regs := false) := RatioResult.ratio x (inclusion x) regs

def ratio : RatioCase → RatioResult
  | .standard a p => fractionResult ⟨a,denominator p⟩
  | .additional n x v y => fractionResult (recompute n (denominator x) v y)
  | .laterAllocationAfterPrevious n v y => fractionResult (recompute n 0 v y)
  | .guaranteedCharitableAnnuityWith2055or2522Deduction a i v => fractionResult ⟨a+i,v⟩ true
  | .nontaxable x => .zeroRatioAmount (zeroPortion x)
  | .timing d => .timeAndValue (dates d)
  | .severance d => .divisions (splitAtAnyTime d)
  | .intent r => .discretion (relief r)

def ratioRule : Article "US:2642" := ⟨direct (fun _ => true) ratio⟩

-- Reg. §26.2642-1(d) examples 1 and 3–4 (historical amounts).
theorem regulatory_fractions :
    inclusion ⟨40000,100000⟩ = 600 ∧
    zeroPortion ⟨true,10000,true,true,true⟩ = 10000 ∧
    inclusion ⟨2000,12000-10000⟩ = 0 ∧ inclusion ⟨0,12000-10000⟩ = 1000 ∧
    inclusion ⟨1,2000⟩ = 999 := by decide +kernel

end TaxLaw.GST
