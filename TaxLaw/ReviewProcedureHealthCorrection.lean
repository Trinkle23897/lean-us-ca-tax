import TaxLaw.ReviewProcedureCommon

namespace TaxLaw.ReviewProcedure
open Lean
open California (Date)
open California.Statute (plusDays)

structure CostYear where
  first : Date
  last : Date
  healthOutlayIncludingPredecessorDollars : Nat
  chargedAgainstCeilingCents : Nat
  deriving Repr, ToJson, FromJson

def CostYear.includes (y : CostYear) (d : Date) :=
  y.first.valid && y.last.valid && y.first.stamp ≤ d.stamp && d.stamp ≤ y.last.stamp

def groupAnchor (subject : CostYear) : Option Date := do
  guard (subject.includes subject.first)
  let finish := Date.mk subject.first.year 12 31
  guard (!subject.includes (Date.mk (subject.first.year + 1) 12 31))
  return if subject.includes finish then finish else subject.last

/-- Each member contributes its tax year containing the §1561 reference
    date. The health outlay is from that member's preceding tax year. -/
def alignedCosts (notice : Bool) (anchor : Date) (years : List CostYear) : Option (Nat × Nat) := do
  guard (years.all fun y => y.includes y.first)
  let [year] := years.filter (·.includes anchor) | none
  if notice then return (0,year.chargedAgainstCeilingCents)
  let [prior] := years.filter (fun y => plusDays 1 y.last == year.first) | none
  return (prior.healthOutlayIncludingPredecessorDollars,year.chargedAgainstCeilingCents)

inductive LimitKind where
  | continuation | chapter100 | benefitReduction
  deriving Repr, ToJson, FromJson, DecidableEq

structure PlanYears where
  subject : CostYear
  subjectPreviousYears : List CostYear
  otherSingleEmployerMembers : List (List CostYear)
  employerAssessment : Bool
  multipleEmployerSpecialPlan : Bool
  reasonableCause : Bool
  willfulNeglect : Bool
  reasonableNoticeDiligence : Bool
  deriving Repr, ToJson, FromJson

def employerCeilingApplies (k : LimitKind) (x : PlanYears) :=
  if k == .benefitReduction then !x.multipleEmployerSpecialPlan && x.reasonableNoticeDiligence
  else x.reasonableCause && !x.willfulNeglect && x.employerAssessment

def sharedCeiling (k : LimitKind) (x : PlanYears) : Option (Date × Nat × Nat) := do
  let day ← groupAnchor x.subject
  let notice := k == .benefitReduction
  let annual ← ((x.subject::x.subjectPreviousYears)::x.otherSingleEmployerMembers).mapM (alignedCosts notice day)
  let cap := if notice then 50000000 else min 50000000 (10 * (annual.map Prod.fst).sum)
  return (day,cap,cap - (annual.map Prod.snd).sum)

def costTerms (k : LimitKind) (x : PlanYears) : Findings :=
  let relevant := employerCeilingApplies k x
  [showIf true (.finding "Employer-year aggregate ceiling applies" relevant),
   showIf (x.multipleEmployerSpecialPlan && (!x.employerAssessment || k == .benefitReduction))
     (.reference (match k with
       | .continuation => "US:4980B/c/4/B"
       | .chapter100 => "US:4980D/c/3/B"
       | .benefitReduction => "US:4980F/c/3/A"))] ++
  if !relevant then []
  else match sharedCeiling k x with
  | none => [showIf true (.missing "One matching current tax year per member and, for health expense caps, the contiguous prior year")]
  | some (day,cap,remaining) =>
    [showIf true (.date day), showIf true (.units "group ceiling in cents" cap),
     showIf true (.units "remaining group ceiling in cents" remaining)]

def fiscalHealthCosts : PlanYears :=
  ⟨⟨⟨2025,1,1⟩,⟨2025,12,31⟩,600000,0⟩,[⟨⟨2024,1,1⟩,⟨2024,12,31⟩,500000,0⟩],
   [[⟨⟨2024,7,1⟩,⟨2025,6,30⟩,200000,0⟩,⟨⟨2025,7,1⟩,⟨2026,6,30⟩,300000,0⟩]],
   true,false,true,false,true⟩

def costRule (k : LimitKind) := ReviewEvidence.rule (costTerms k) fiscalHealthCosts

theorem common_date_distinct_years :
    sharedCeiling .continuation fiscalHealthCosts = some (⟨2025,12,31⟩,7000000,7000000) ∧
    sharedCeiling .benefitReduction fiscalHealthCosts = some (⟨2025,12,31⟩,50000000,50000000) ∧
    groupAnchor ⟨⟨2025,1,1⟩,⟨2025,5,31⟩,200,0⟩ = some ⟨2025,5,31⟩ ∧
    sharedCeiling .chapter100 {fiscalHealthCosts with subjectPreviousYears := []} = none :=
  by decide +kernel

/-- Per coverage option, projected expenses left to the beneficiary after
    adjudication of the same actual claims incurred since the failure. -/
structure CoverageCost where
  beneficiaryPremiumCents : Nat
  unreimbursedByClaimCents : List Nat
  otherCostsCents : Nat
  deriving Repr, ToJson, FromJson

def CoverageCost.total (s : CoverageCost) :=
  s.beneficiaryPremiumCents + s.unreimbursedByClaimCents.sum + s.otherCostsCents

structure RestoredCoverage where
  failure : Date
  restoration : Date
  claimsInOrder : List (Date × Nat)
  optionsOpenToBeneficiary : List CoverageCost
  actualIncludingCostsOfFailure : CoverageCost
  separateRestitutionPaidCents : Nat
  feasibleRetroactiveChangesStillOutstanding : List String
  deriving Repr, ToJson, FromJson

def coverageShortfall (x : RestoredCoverage) : Option (Nat × Nat × Bool) := do
  guard (x.failure.valid && x.restoration.valid && x.failure.stamp ≤ x.restoration.stamp &&
    x.claimsInOrder.all (fun (d,_) => d.valid && x.failure.stamp ≤ d.stamp && d.stamp ≤ x.restoration.stamp))
  guard ((x.actualIncludingCostsOfFailure::x.optionsOpenToBeneficiary).all (fun c =>
    c.unreimbursedByClaimCents.length == x.claimsInOrder.length &&
    (c.unreimbursedByClaimCents.zip x.claimsInOrder).all (fun (n,_,gross) => n ≤ gross)))
  let best ← (x.optionsOpenToBeneficiary.map CoverageCost.total).min?
  let short := x.actualIncludingCostsOfFailure.total - x.separateRestitutionPaidCents - best
  return (best,short,short == 0 && x.feasibleRetroactiveChangesStillOutstanding.isEmpty)

def restorationTerms (x : RestoredCoverage) : Findings :=
  match coverageShortfall x with
  | none => [showIf true (.missing "Actual post-failure claims and cost of every available coverage on those claims")]
  | some (best,short,done) =>
    [showIf true (.units "lowest beneficiary cost in cents" best),
     showIf true (.units "unrestored financial loss in cents" short),
     showIf true (.finding "§4980B(g)(4) correction for this beneficiary" done),
     showIf done (.date x.restoration)] ++
     x.feasibleRetroactiveChangesStillOutstanding.map (fun item => showIf true (.duty item))

def cobraCosts : RestoredCoverage :=
  ⟨⟨2025,2,1⟩,⟨2025,3,30⟩,[(⟨2025,3,15⟩,210000)],
    [⟨160000,[130000],0⟩,⟨180000,[80000],0⟩],⟨180000,[100000],0⟩,20000,[]⟩

def restorationRule : ReviewEvidence.Rule := ReviewEvidence.rule restorationTerms cobraCosts

theorem lower_premium_need_not_restore :
    coverageShortfall cobraCosts = some (260000,0,true) ∧
    coverageShortfall {cobraCosts with separateRestitutionPaidCents := 19999} = some (260000,1,false) ∧
    coverageShortfall {cobraCosts with feasibleRetroactiveChangesStillOutstanding := ["Remove gap"]} =
      some (260000,0,false) := by decide +kernel

end TaxLaw.ReviewProcedure
