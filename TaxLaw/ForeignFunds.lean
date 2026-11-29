import TaxLaw.DebtDisposition
namespace TaxLaw.Markets
open SourceReading Lean
open California (Date)

structure ForeignShares where
  usSellsForeign : Bool
  maximumVoteWhileControlledInFiveYears : Fraction
  redemption303 : Bool
  gainAfter1248g2Exclusions : Nat
  provenAttributableEP : Option Nat
  individualLongCapitalAsset : Bool
  provenProRataHypotheticalLessForeignTax : Option Nat
def dividend1248 (x : ForeignShares) :=
  min x.gainAfter1248g2Exclusions (x.provenAttributableEP.getD x.gainAfter1248g2Exclusions)
def required1248 (x : ForeignShares) :=
  let v := x.maximumVoteWhileControlledInFiveYears
  x.usSellsForeign && !x.redemption303 && v.valid && 10*v.owned ≥ v.total
-- The second component, when present, describes the ceiling:
-- the first amount plus attributable long-term tax on the second.
def ceiling1248 (x : ForeignShares) :=
  if x.individualLongCapitalAsset then x.provenProRataHypotheticalLessForeignTax.map
     (fun n => (n,dividend1248 x-n)) else none
def foreignSale : Article "US:1248" :=
  ⟨direct required1248 (fun x => (dividend1248 x,ceiling1248 x))⟩
theorem foreign_proof (x : ForeignShares) (h : x.provenAttributableEP = none)
    (k : x.provenProRataHypotheticalLessForeignTax = none) :
    dividend1248 x = x.gainAfter1248g2Exclusions ∧ ceiling1248 x = none := by
  simp [dividend1248,ceiling1248,h,k]

-- Inputs after income exclusions, regulatory asset averaging and
-- look-through elimination. Never form a ratio for a zero denominator.
structure ForeignTest where
  foreign : Bool
  passivePartGross : Fraction
  passiveAssetShare : Fraction
  publiclyTraded : Bool
  controlled : Bool
  adjustedBasisElection : Bool
  is951bShareholder : Bool
  onlyOptionWithoutProof : Bool
  deriving Repr, ToJson, FromJson
def basisAssets (p : ForeignTest) :=
  !p.publiclyTraded && (p.controlled || p.adjustedBasisElection)
def cfcOverlap2025 (p : ForeignTest) :=
  p.controlled && p.is951bShareholder && !p.onlyOptionWithoutProof
def lookThrough25 (hold : Fraction) := hold.valid && 4*hold.owned ≥ hold.total
def passiveThreshold (p : ForeignTest) :=
  (p.passivePartGross.total > 0 && 4*p.passivePartGross.owned ≥ 3*p.passivePartGross.total) ||
      2*p.passiveAssetShare.owned ≥ p.passiveAssetShare.total
def candidate (p : ForeignTest) :=
  p.foreign && p.passivePartGross.owned ≤ p.passivePartGross.total && p.passiveAssetShare.valid
def qualifyingInsurer (subjectL electedAndPredominantRunoffOrRating : Bool) (liability assets : Nat) :=
  subjectL && assets > 0 &&
    (4*liability > assets || (electedAndPredominantRunoffOrRating && 10*liability ≥ assets))
def annualFund (p : ForeignTest) := passiveThreshold p && !cfcOverlap2025 p
def testFund : Article "US:1297" :=
  ⟨checked candidate cfcOverlap2025 passiveThreshold (fun _ => false) annualFund
    (by intro x _; cases h : cfcOverlap2025 x <;> simp [annualFund,h])⟩

structure FundHistory where
  current : ForeignTest
  holderOrPredecessorTaint : Bool
  purgedWithEffectiveElection : Bool
  qualifyingNewOrChangedBusinessAndSecretaryFinding : Bool
  verifiedNeitherNextYearPassive : Option Bool
  deriving Repr, ToJson, FromJson
def fundNow (x : FundHistory) : Option Bool :=
  if !candidate x.current then none else
  if cfcOverlap2025 x.current then some false else
  if x.holderOrPredecessorTaint && !x.purgedWithEffectiveElection then some true else
  if !passiveThreshold x.current then some false else
  if x.qualifyingNewOrChangedBusinessAndSecretaryFinding
    then x.verifiedNeitherNextYearPassive.map Bool.not else some true
def attributeViaCompany (passiveEvenWithoutOverlap : Bool) (interest : Fraction) :=
  interest.valid && (passiveEvenWithoutOverlap || 2*interest.owned ≥ interest.total)
def holdingFund : Article "US:1298" :=
  ⟨direct (fun x : FundHistory => candidate x.current) fundNow⟩
def ordinaryTest (income assets : Nat) : FundHistory :=
  ⟨⟨true,⟨income,100⟩,⟨assets,100⟩,true,false,false,false,false⟩,false,false,false,none⟩
theorem qualification_boundary :
    fundNow (ordinaryTest 74 49) = some false ∧ fundNow (ordinaryTest 75 49) = some true ∧
    fundNow (ordinaryTest 0 50) = some true ∧
    fundNow {(ordinaryTest 76 0) with qualifyingNewOrChangedBusinessAndSecretaryFinding := true} = none ∧
    qualifyingInsurer true false 25 100 = false ∧ qualifyingInsurer true true 10 100 = true :=
  by decide +kernel
end TaxLaw.Markets
