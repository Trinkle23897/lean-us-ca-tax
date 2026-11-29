import TaxLaw.LocalRoll
namespace TaxLaw.CountyMarket
open SourceReading Procedure Merchants Lean
def needed (resolution change exemption homeowner appraiser : Bool) :=
 resolution && !appraiser && (change || (exemption && !homeowner))
theorem preparation_only (localOption owner qualified : Bool) :
 needed localOption false false owner qualified = false := by simp [needed]
structure Coursework where
 advanced : Bool
 approvedHours : Nat
 unusedEligibleMostRecentFirst : List Nat
 deriving Repr,ToJson,FromJson
def life (advanced : Bool) := if advanced then 2 else 3
def deficit (q : Coursework) :=
 (if q.advanced then 12 else 24) -
 (q.approvedHours+(q.unusedEligibleMostRecentFirst.take (life q.advanced)).sum)
theorem stale_carry (q : Coursework) (old : List Nat)
 (h : (q.unusedEligibleMostRecentFirst).length ≥ life q.advanced) :
 deficit {q with unusedEligibleMostRecentFirst:=q.unusedEligibleMostRecentFirst++old} = deficit q := by
 simp [deficit,List.take_append, Nat.sub_eq_zero_of_le h]
def disclosed (form mandated87300 duplicate : Bool) :=
 form || (mandated87300 && duplicate)
def provisional (interim eligible electedOrAppointed renewal : Bool) (months : Nat) :=
 eligible && !renewal && months > 0 && (electedOrAppointed || months ≤ (if interim then 48 else 12))
def employeeAppraiser : Article "CA:670" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (coveredEmployee,elected,assessorOffice,validAppraiserOrAdvanced) := q
    !coveredEmployee || (elected && !assessorOffice) || validAppraiserOrAdvanced)⟩
def appraisalHours : Article "CA:671" :=
  ⟨onFacts deficit⟩
def corporateDisclosure : Article "CA:672" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (annualRequiredForm,mandated,duplicate) := q
    disclosed annualRequiredForm mandated duplicate)⟩
def limitedAppraiser : Article "CA:673" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (newEligible,examinationQualifiedOrFoundCompetentOrAssessor,renewal,months) := q
    provisional false (newEligible && examinationQualifiedOrFoundCompetentOrAssessor) false renewal months)⟩
def analystRequired : Article "CA:674" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (countyAdopted,decidesOwnership,decidesExemption,homeowner,qualifiedAppraiser) := q
    needed countyAdopted decidesOwnership decidesExemption homeowner qualifiedAppraiser)⟩
def analysisHours : Article "CA:675" :=
  ⟨onFacts deficit⟩
def entityDisclosure : Article "CA:676" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (entityForm,mandated,duplicate) := q
    disclosed entityForm mandated duplicate)⟩
def limitedAnalyst : Article "CA:677" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (newlyEligible,assessor,renewal,months) := q
    provisional false newlyEligible assessor renewal months)⟩
def interimAnalyst : Article "CA:678" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (incumbentDecisionMaker,assessor,renewal,months) := q
    provisional true incumbentDecisionMaker assessor renewal months)⟩
def canPrepare : Article "CA:679" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (onlyPrepares,responsibleDecisions) := q
    onlyPrepares && !responsibleDecisions)⟩
def optIn : Article "CA:680" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (recommendedByAssessor,adoptedResolution) := q
    recommendedByAssessor && adoptedResolution)⟩
def contractControls : Article "CA:681" :=
  ⟨onFacts (fun q : Bool × Nat × Bool × Bool × Bool × Option Nat =>
    let (external,bids,fixedOrCappedHourly,mandatedLanguage,noRetentionAndDisclosureRules,purgeReturnAndAttestationDays) := q
    if external then some (bids≥2 && fixedOrCappedHourly && mandatedLanguage && noRetentionAndDisclosureRules && purgeReturnAndAttestationDays.all (·≤90)) else none)⟩
end TaxLaw.CountyMarket
