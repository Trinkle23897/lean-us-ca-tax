import TaxLaw.Restructuring

namespace TaxLaw.Reorg
open SourceReading Lean

structure Operations where
  activeImmediatelyAfter : Bool
  activeMonths : Nat
  prohibitedAcquisitionBusinessOrControlWithinFiveYears : Bool
  deriving Repr, FromJson, ToJson

def active (s : Operations) := s.activeImmediatelyAfter && s.activeMonths ≥ 60 &&
  !s.prohibitedAcquisitionBusinessOrControlWithinFiveYears

structure Separation where
  corporatePurposeContinuityAndEligibleConsideration : Bool
  voteBeforeBP : Nat
  othersBeforeBP : List Nat
  distributesAll : Bool
  voteDistributedBP : Nat
  othersDistributedBP : List Nat
  retentionReasonAccepted : Bool
  principallyDistributesEP : Bool
  immediatelyBeforeOnlySecuritiesOfSeparatedCompanies : Bool
  retained : Operations
  issued : Operations
  disqualifyingIntragroupPlan : Bool
  reitOnEitherSide : Bool
  bothREITsOrThreeYearException : Bool
  /-- Greatest investment fraction among companies with a new
      ≥50% owner in §355(g). Denominator positive. -/
  investmentAssetsWithNewHolder : Nat
  totalAssetsOfThatIssuer : Nat
  deriving Repr, ToJson, FromJson

def permitted355 (x : Separation) :=
  x.corporatePurposeContinuityAndEligibleConsideration && controls x.voteBeforeBP x.othersBeforeBP &&
    (x.distributesAll || (controls x.voteDistributedBP x.othersDistributedBP && x.retentionReasonAccepted)) &&
    !x.principallyDistributesEP && (x.immediatelyBeforeOnlySecuritiesOfSeparatedCompanies || active x.retained) &&
    active x.issued && !x.disqualifyingIntragroupPlan && (!x.reitOnEitherSide || x.bothREITsOrThreeYearException) &&
    3*x.investmentAssetsWithNewHolder < 2*x.totalAssetsOfThatIssuer

structure Change where
  disqualifiedPurchaseOrTraceMaximumBP : Nat
  partOfPlanAcquiredAfterExceptionsBP : Nat
  fourYearAcquisitionPresumptionBP : Nat
  presumptionDefeated : Bool
  sameGroupException : Bool
  deriving Repr, ToJson, FromJson

def notQualifiedProperty (z : Change) :=
  z.disqualifiedPurchaseOrTraceMaximumBP ≥ 5000 || (!z.sameGroupException &&
    (z.partOfPlanAcquiredAfterExceptionsBP ≥ 5000 ||
     (z.fourYearAcquisitionPresumptionBP ≥ 5000 && !z.presumptionDefeated)))

def spinoff : Article "US:355" :=
  ⟨checked (fun a : Separation × Change => permitted355 a.1)
    (fun a => notQualifiedProperty a.2)
    (fun _ => (true,true)) (fun _ => (true,false))
    (fun a => (true,!(notQualifiedProperty a.2))) (by
      intro a _; cases notQualifiedProperty a.2 <;> simp)⟩

structure Spin where
  purposes : Separation
  later : Change
  groupCostOfSeparatedShares : Nat
  groupDistributedFMV : Nat
  ownerOldBasisCents : Nat
  ownerRetainedValueCents : Nat
  ownerReceivedValueCents : Nat
  firm : Corp.Corporation2025
  /-- Single distributing and controlled company. Pro rata
      common stock, no other property, same bases, all asset
      values, regulatory conditions and attribution adjudicated. -/
  singleDistributionAndAmountsQualifiedConfirmed : Bool
  deriving Repr, ToJson, FromJson

def allocateSpin (x : Spin) := min x.ownerOldBasisCents (DRD.ratio x.ownerReceivedValueCents
  (x.ownerRetainedValueCents+x.ownerReceivedValueCents) x.ownerOldBasisCents)

def issuerSpin (s : Spin) := if notQualifiedProperty s.later then
  s.groupDistributedFMV-s.groupCostOfSeparatedShares else 0

theorem distinct_effects (s : Spin) (c : Change) :
    allocateSpin {s with later := c} = allocateSpin s ∧
    (notQualifiedProperty c = false → issuerSpin {s with later := c} = 0) := by
  constructor
  · rfl
  · intro h; simp [issuerSpin,h]

structure Split where
  corporateRecognition : Bool
  issuerGain : Nat
  stockholderRecognizes : Nat
  retainedCents : Nat
  obtainedCents : Nat
  company : Corp.Both
  deriving Repr, ToJson

def separate (s : Spin) : Except String Split := do
  let p := s.purposes
  let z := s.later
  if !s.singleDistributionAndAmountsQualifiedConfirmed || !Payout.commonC s.firm ||
     !permitted355 p || s.ownerReceivedValueCents == 0 || s.ownerRetainedValueCents == 0 ||
     s.ownerReceivedValueCents > s.groupDistributedFMV*100 ||
     p.voteDistributedBP > p.voteBeforeBP || (p.distributesAll && p.voteDistributedBP != p.voteBeforeBP) ||
     !p.othersBeforeBP.isEmpty || !p.othersDistributedBP.isEmpty ||
     [p.voteBeforeBP,z.fourYearAcquisitionPresumptionBP,z.disqualifiedPurchaseOrTraceMaximumBP,
       z.partOfPlanAcquiredAfterExceptionsBP].any (· > 10000) then
    throw "Review §355 eligibility, tax avoidance, linked acquisitions, related parties and shareholder classification"
  let n := issuerSpin s
  let co ← Corp.calculate (Payout.gainCompany s.firm n n)
  let a := allocateSpin s
  return ⟨notQualifiedProperty z,n,0,s.ownerOldBasisCents-a,a,co⟩

def spin (pct : Nat) : Spin :=
  let unit := Operations.mk true 60 false
  let ok : Separation := ⟨true,10000,[],true,10000,[],false,false,false,unit,unit,
    false,false,false,0,1⟩
  ⟨ok,⟨0,pct,pct,false,false⟩,500000,900000,6000000,7500000,2500000,Cases.company,true⟩

theorem planned_half :
    issuerSpin (spin 4999) = 0 ∧ issuerSpin (spin 5000) = 400000 ∧
    allocateSpin (spin 4999) = 1500000 := by decide +kernel

end TaxLaw.Reorg
