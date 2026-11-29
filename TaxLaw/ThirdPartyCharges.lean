import TaxLaw.PositionsPrepared
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
structure Appraisal where
  filedOn : Date
  foreseeUse : Bool
  substantialOrGrossQualifyingMisstatement : Bool
  establishedMoreLikelyProper : Bool
  fees : Nat
  attributableUnderpayment : Nat
def improperValue (us : Bool) (x : Appraisal) :=
  if (us || x.filedOn.year≥2011) && x.foreseeUse &&
     x.substantialOrGrossQualifyingMisstatement && !x.establishedMoreLikelyProper
  then min (max (10*x.attributableUnderpayment) 100000) (125*x.fees) else 0
def valueUS : Article "US:6695A" := ⟨onFacts (improperValue true)⟩
def valueCA : Article "CA:19185" := ⟨onFacts (improperValue false)⟩
theorem fee_ceiling (b : Bool) (x : Appraisal) : improperValue b x ≤ 125*x.fees := by
  unfold improperValue;split <;> omega
structure Energy where
  issued : Date
  coveredCertificationForeseeableUse : Bool
  knowingOrNegligentMaterialErrorAsDefined : Bool
  disallowedApplicableCredit : Bool
  understatement : Nat
  taxRequired : Nat
  solelyDue : Nat
  reasonableWithoutWillfulNeglect : Bool
def energyFee (x : Energy) :=
  if x.issued.year > 2025 && x.coveredCertificationForeseeableUse &&
    x.knowingOrNegligentMaterialErrorAsDefined && x.disallowedApplicableCredit &&
    100*x.understatement > min (5*x.taxRequired) 10000000 && !x.reasonableWithoutWillfulNeglect
  then max (10*x.solelyDue) 500000 else 0
def energy : Article "US:6695B" := ⟨onFacts energyFee⟩
theorem not_issued_yet (x : Energy) (before : x.issued.year ≤ 2025) :
    energyFee x = 0 := by simp [energyFee,Nat.not_lt.mpr before]
def falseDonation (us : Bool) := direct
  (fun q : Date × Bool × Bool => (us || q.1.stamp > 20110101) && q.2.1 && q.2.2)
  (fun (_date,_identified170e7CRelatedUse,_knownUnintended) => 10000)
def donated : Article "US:6720B" := ⟨falseDonation true⟩
def donatedCA : Article "CA:19186" := ⟨falseDonation false⟩
def limitations : Article "US:6696" :=
 ⟨onFacts (fun q : Date × Date × Bool × Bool × Bool =>
   let (filed,paid,energyCharge,sec6694b,clearedD) := q
   let interval := if energyCharge then 72 else 36
   (if sec6694b then none else some (months filed interval),
    if clearedD then none else some (months paid interval)))⟩
def stateProcess : Article "CA:19168" :=
 ⟨direct (fun numberOfPenalty : Nat => [19166,19167].contains numberOfPenalty)
     (fun _ => ("Additional to other penalties","Article 3 deficiency procedure inapplicable"))⟩
def dataMisuse (general crime : Nat) := min 10000 (250*general) + min 50000 (1000*crime)
def disclosures : Article "US:6713" :=
  ⟨onFacts (fun q : Nat × Nat => dataMisuse q.1 q.2)⟩
theorem limits_separate (ordinary severe : Nat) :
    dataMisuse ordinary severe ≤ 60000 := by unfold dataMisuse;omega
end TaxLaw.Preparers
