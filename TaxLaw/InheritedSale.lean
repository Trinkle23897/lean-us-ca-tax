import TaxLaw.ExecutorDecision
namespace TaxLaw.Norms
open Lean
open Succession
open California (Date)
-- Public worked model. US domiciliary, death February 5,
-- 2025, no credits other than the ordinary unified credit,
-- and no prior gifts, GST, debt, liens, ownership exceptions
-- or marital/charitable interests. One unbuilt CA investment
-- parcel passes outright. Remaining property is cash.
structure LandInheritance where
  unchangedCash : Nat
  previousAssessment : Nat
  marketAtDeath : Nat
  firstDistribution : Date
  alternateAppraisalDate : Date
  marketAtAlternate : Nat
  executorElectsOnForm706 : Bool
  form706Submitted : Date
  netSale : Nat
  saleDate : Date
  noBasisOrAssessmentExceptionsAndFactsSettled : Bool
  deriving Repr,ToJson,FromJson

def assetAppraisal (x : LandInheritance) :=
  appraisal (ordinaryYear 0).death (some x.firstDistribution) false
    ⟨x.marketAtDeath,x.alternateAppraisalDate,x.marketAtAlternate,0,0⟩
def landEstate (x : LandInheritance) : EstateYear :=
  let a := ordinaryYear 0
  {a with
    alternateElect := x.executorElectsOnForm706,
    estateFiling := {a.estateFiling with completeFiled := some x.form706Submitted},
    items := [⟨1,.ownedOrDeemed x.unchangedCash,none,some x.unchangedCash⟩,
              ⟨2,.ownedOrDeemed x.marketAtDeath,some x.firstDistribution,assetAppraisal x⟩],
    alternate := some noExtra}

-- The heir has a separate income tax return. Do not
-- include an illustrative annual levy as cash property tax
-- paid on Schedule A or as a liability on the estate.
structure InheritedResult where
  estate : EstateDetail
  incomeBasis : Nat
  assessmentAtDeath : Nat
  longGain : Int
  heir : Personal.Output
  estateAndIncomeCents : Int
  deriving Repr,ToJson
def inheritAndSell (x : LandInheritance) : Except String InheritedResult := do
  let y := landEstate x
  if !x.noBasisOrAssessmentExceptionsAndFactsSettled || !x.firstDistribution.valid2025 ||
      x.firstDistribution.stamp < y.death.stamp || !x.saleDate.valid2025 ||
      x.saleDate.stamp < x.firstDistribution.stamp ||
      x.form706Submitted.stamp < (later y.death 6).stamp then
    throw "Verify outright transfer of an investment parcel, dates, whole estate appraisals and exclusions"
  let a ← resolveEstate y
  if x.executorElectsOnForm706 && !a.chosenAlternate then
    throw "The requested alternate-valuation election failed the two-decreases test or filing deadline."
  let p := inheritedFee y.death x.marketAtDeath x.marketAtAlternate a.chosenAlternate
  let b := Disposition.deathBasis p
  let ch := Realty.value (outrightLand y.death x.marketAtDeath x.previousAssessment) x.previousAssessment
  let holding := Assets.holding (.death (Disposition.applies1014 p) (x.saleDate.stamp ≤ (later y.death 12).stamp))
  if holding != .deemLong then throw "Establish the heir's holding period"
  let gain := (x.netSale:Int)-b
  let h := {California.Examples.worker with longTermGains := gain}
  let r ← Personal.calculate {base := {California.Examples.owner with household := h}}
  return ⟨a,b,ch.transferDateBase,gain,r,(a.totalCents:Int)+100*r.netTax⟩

def stockOfLand (elect : Bool) : LandInheritance :=
  ⟨15290000,220000,1200000,⟨2025,5,1⟩,⟨2025,5,1⟩,900000,elect,⟨2025,10,3⟩,
   1260000,⟨2025,10,21⟩,true⟩
theorem basis_comparison (x : LandInheritance) :
    let d := (landEstate x).death
    let chosen := Disposition.deathBasis (inheritedFee d x.marketAtDeath x.marketAtAlternate true)
    let normal := Disposition.deathBasis (inheritedFee d x.marketAtDeath x.marketAtAlternate false)
    ((x.netSale:Int)-chosen) - ((x.netSale:Int)-normal) = (x.marketAtDeath:Int)-x.marketAtAlternate := by
  have p (elected : Bool) := (separate_bases (landEstate x).death x.marketAtDeath
                                x.previousAssessment x.marketAtAlternate elected).2.1
  simp [p]; omega
end TaxLaw.Norms
