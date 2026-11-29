import TaxLaw.CrossListSale
import TaxLaw.SpinOff
namespace TaxLaw.JointCondition
open Lean
open Reorg
-- Five-year facts include all attributed dealings. Count consecutive
-- months up to and including distribution. Members grouped under
-- §§355(b)(2)(D),(3),1504(a) are counted as one before entering these facts.
structure BusinessRun where
  operates : Bool
  continuousMonths : Nat
  acquiredBusinessWithRecognition : Bool
  acquisitionsOfControlInsidePeriodRecognize : List Bool
  deriving Repr,ToJson,FromJson
def oldControl (x : BusinessRun) := !(x.acquisitionsOfControlInsidePeriodRecognize.any id)
def historicalOps (x : BusinessRun) : Operations :=
  ⟨x.operates,x.continuousMonths,x.acquiredBusinessWithRecognition || !oldControl x⟩

theorem five_years (x : BusinessRun) :
    preview activeFive [(30,x.operates),(31,x.continuousMonths ≥ 60),
      (32,!x.acquiredBusinessWithRecognition),(33,oldControl x)] = some .trueOnly ↔
      active (historicalOps x) := by
  apply_list activeFive
  simp [historicalOps,active]; grind

def afterSeparation (assetsLimited : Bool) (retained : Operations) (issuers : List Operations) :=
  !issuers.isEmpty && (assetsLimited || active retained) && issuers.all active
theorem each_controlled (q : Bool) (r : Operations) (cs : List Operations) :
    afterSeparation q r cs ↔ cs ≠ [] ∧ (q ∨ active r) ∧ ∀ v ∈ cs, active v := by
  simp [afterSeparation]; grind

def retainedStockOK (p : Separation) :=
  p.distributesAll || (controls p.voteDistributedBP p.othersDistributedBP && p.retentionReasonAccepted)
def overrideCleared (x : Separation) :=
  !x.disqualifyingIntragroupPlan && (!x.reitOnEitherSide || x.bothREITsOrThreeYearException) &&
    3*x.investmentAssetsWithNewHolder < 2*x.totalAssetsOfThatIssuer
theorem shareholder_preconditions (p : Separation) :
    permitted355 p ↔ overrideCleared p ∧
      preview spinEligibility
        [(1,p.corporatePurposeContinuityAndEligibleConsideration && controls p.voteBeforeBP p.othersBeforeBP),
         (5,!p.principallyDistributesEP),
         (6,afterSeparation p.immediatelyBeforeOnlySecuritiesOfSeparatedCompanies p.retained [p.issued]),
         (7,retainedStockOK p)] = some .trueOnly := by
  apply_list spinEligibility
  simp [afterSeparation,permitted355,retainedStockOK,overrideCleared]
  grind

theorem recognition_is_separate (s : Spin) (r : Split) (ok : separate s = .ok r) :
    permitted355 s.purposes ∧ r.stockholderRecognizes = 0 ∧
    r.retainedCents+r.obtainedCents = s.ownerOldBasisCents ∧
    (r.issuerGain > 0 ↔ notQualifiedProperty s.later ∧
      s.groupDistributedFMV > s.groupCostOfSeparatedShares) := by
  simp only [separate] at ok
  split at ok <;> try contradiction
  cases k : Corp.calculate (Payout.gainCompany s.firm (issuerSpin s) (issuerSpin s)) <;>
    simp only [k,Bind.bind,Except.bind] at ok <;> try contradiction
  rw [←Except.ok.inj ok]
  have pc : permitted355 s.purposes := by grind
  dsimp only
  refine ⟨pc,rfl,?_,?_⟩
  · simp only [allocateSpin]; omega
  · unfold issuerSpin; split <;> grind

-- §368(a)(1)(G), (a)(3). The case must be either under Title 11
-- or a qualifying state or federal receivership, foreclosure or similar case.
def courtFiling (k : Plan) (qualifyingCase party planApproval transferAnd354to356 : Bool) : Plan :=
  {k with courtPlanTransferWithDistribution := qualifyingCase && party && planApproval && transferAnd354to356}

theorem approved_reorganization (k : Plan) (p q : Bool)
    (valid : k.applicableRegulatoryRequirementsIncludingContinuityAndBusinessPurpose)
    (eligible : !k.disqualifyingInvestmentCompanies) :
    preview courtPlan [(38,p),(39,q)] = some .trueOnly →
      kinds (courtFiling k true p q true) = [.courtG] := by
  apply_list courtPlan
  intro i j
  apply court_priority <;> simp_all [courtFiling]
end TaxLaw.JointCondition
