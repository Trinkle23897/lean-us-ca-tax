import TaxLaw.ElectingAnAssetPurchase

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Reg. §1.338-8(a),(b),(d),(j). A §338(h)(10) lower-tier
-- acquisition can itself supply assets for the consistency test
-- of an unelected higher-tier target.
structure LinkedProperty where
  on : Date
  realized : Nat
  beforeBasis : Nat
  basisOtherwise : Nat
  sellerTargetOrIncludedAffiliate : Bool := false
  reflectedInTargetStockUnder150232 : Bool := false
  buyerGroupOwnsImmediatelyAndOnAcquisition : Bool := false
  indirectDividendOrCFCExtensionApplies : Bool := false
  ordinaryCourse : Bool := false
  whollyReferenceBasis : Bool := false
  issuerInstrumentExceptCoveredCFC : Bool := false
  -- Reg. §1.338-8(h)(3), including the §1291 counterfactual.
  dividend1248OnCoveredCFCStock : Nat := 0
  attributableToAnotherCarriedAsset : Nat := 0
  identifiedByService : Bool := false
  sameArrangement : Bool := false
  subsequentDomestic351OrContributionWithoutGain : Option Date := none
  returnDueForFinalElectionYear : Option Date := none
  deriving Repr, FromJson, ToJson
structure LinkedDisposals where
  -- If ordinary eligibility fails, Reg. §1.338-8(j)(2) can
  -- extend the acquisition period *for consistency purposes*.
  arrangedLongPurchase : Option (Date × Date) := none
  extendedConsistencyPeriod : Option (Date × Date) := none
  affiliateStockAcquisitionsInPeriod : Bool := false
  items : List LinkedProperty
  selected : Nat
  completeRegulatedArrangementsAffiliateAndConduitFindings : Bool
  deriving Repr, FromJson, ToJson
structure ConsistencyDates where
  start : Date
  acquired : Date
  first : Date
  last : Date
  elected : Bool
  deriving Repr, DecidableEq, ToJson
def appliesOver (x : Election338) (r : LinkedDisposals) : Option ConsistencyDates := do
  guard (verified338 x && x.corporateBuyerAndTarget &&
    r.completeRegulatedArrangementsAffiliateAndConduitFindings)
  let (start,day,election) ← match decision338 x with
    | some d => some (d.periodStart,d.acquired,d.elected)
    | none => do
      guard (purchaseDay x).isNone
      let (begin,finish) ← r.arrangedLongPurchase
      guard ((ISO.afterMonths begin 12).valid && (ISO.afterMonths begin 12).stamp ≤ finish.stamp)
      pure (begin,finish,false)
  let prior := anniversaryBefore start 1
  let later := ISO.afterMonths day 12
  let (a,b) := r.extendedConsistencyPeriod.getD (prior,later)
  guard ([start,day,prior,later,a,b].all Date.valid && a.stamp ≤ prior.stamp && later.stamp ≤ b.stamp)
  return ⟨start,day,a,b,election⟩
def inConsistency (d : ConsistencyDates) (a : LinkedProperty) :=
  d.first.stamp ≤ a.on.stamp && a.on.stamp ≤ d.last.stamp
def directConsistency (d : ConsistencyDates) (a : LinkedProperty) :=
  a.sellerTargetOrIncludedAffiliate && a.on.stamp ≤ d.acquired.stamp &&
    a.reflectedInTargetStockUnder150232 && a.buyerGroupOwnsImmediatelyAndOnAcquisition
def carryCandidate (d : ConsistencyDates) (a : LinkedProperty) :=
  !d.elected && inConsistency d a && a.on.stamp ≥ 19820901 &&
    (directConsistency d a || a.indirectDividendOrCFCExtensionApplies) &&
    !a.ordinaryCourse && !a.whollyReferenceBasis && !a.issuerInstrumentExceptCoveredCFC &&
    !a.identifiedByService && a.beforeBasis ≤ a.basisOtherwise
def mitigate338 (a : LinkedProperty) :=
  a.subsequentDomestic351OrContributionWithoutGain.any (fun later =>
    a.returnDueForFinalElectionYear.any (fun due => later.stamp < due.stamp))
structure SeparateBasis where
  period : ConsistencyDates
  otherwiseCoveredValue : Nat
  carries : Bool
  assetBasis : Nat
  basisForSubsequentStock : Option Nat
  deriving Repr, DecidableEq, ToJson
def separateBasis338 (x : Election338) (s : LinkedDisposals) : Option SeparateBasis := do
  let p ← appliesOver x s
  let a ← s.items[s.selected]?
  guard (s.items.all (fun b => b.on.valid &&
      b.attributableToAnotherCarriedAsset ≤ b.dividend1248OnCoveredCFCStock &&
      (!b.issuerInstrumentExceptCoveredCFC || b.dividend1248OnCoveredCFCStock == 0)) &&
    a.subsequentDomestic351OrContributionWithoutGain.all (fun t =>
      t.valid && a.on.stamp ≤ t.stamp && a.returnDueForFinalElectionYear.isSome) &&
    a.returnDueForFinalElectionYear.all (fun t => t.valid && p.acquired.stamp ≤ t.stamp))
  let considered := ((s.items.filter (carryCandidate p)).map (·.realized)).sum
  let required := carryCandidate p a && (a.sameArrangement || considered > 250000)
  let increase := a.dividend1248OnCoveredCFCStock-a.attributableToAnotherCarriedAsset
  let assetBasis := if required then a.beforeBasis+increase else a.basisOtherwise
  let forStock := a.subsequentDomestic351OrContributionWithoutGain.map fun _ =>
    if required && mitigate338 a then a.basisOtherwise else assetBasis
  return ⟨p,considered,required,assetBasis,forStock⟩
theorem election_excludes_carry (d : ConsistencyDates) (a : LinkedProperty) (h : d.elected) :
    carryCandidate d a = false := by simp [carryCandidate,h]
def assetWithoutForm := {targetAfterRedemption with form8023 := none}
def linkedInvestment (added : Nat) : LinkedDisposals :=
  let a : LinkedProperty :=
    {on := ⟨2024,12,1⟩,realized := 230000,beforeBasis := 60000,basisOtherwise := 230000,
     sellerTargetOrIncludedAffiliate := true,reflectedInTargetStockUnder150232 := true,
     buyerGroupOwnsImmediatelyAndOnAcquisition := true,
     subsequentDomestic351OrContributionWithoutGain := some ⟨2026,11,1⟩,
     returnDueForFinalElectionYear := some ⟨2027,4,15⟩}
  let b := {a with
    realized := added,beforeBasis := 2500,basisOtherwise := added,
    subsequentDomestic351OrContributionWithoutGain := none,returnDueForFinalElectionYear := none}
  {items := [a,b],selected := 0,completeRegulatedArrangementsAffiliateAndConduitFindings := true}
def affectedProperty (form : Election338) (added : Nat) :=
  (separateBasis338 form (linkedInvestment added)).map
    (fun r => (r.period.elected,r.assetBasis,r.basisForSubsequentStock))
theorem asset_consistency_without_forced_election :
    affectedProperty assetWithoutForm 20000 = some (false,230000,some 230000) ∧
    affectedProperty assetWithoutForm 20001 = some (false,60000,some 230000) ∧
    affectedProperty targetAfterRedemption 20001 = some (true,230000,some 230000) := by decide +kernel
def affiliateSharesCarried : LinkedDisposals :=
  let other : LinkedProperty :=
    {on := ⟨2025,1,10⟩,realized := 200000,beforeBasis := 100000,basisOtherwise := 200000,
     indirectDividendOrCFCExtensionApplies := true,sameArrangement := true}
  let shares := {other with
    on := ⟨2025,5,1⟩,beforeBasis := 600000,basisOtherwise := 1500000,realized := 1500000,
    dividend1248OnCoveredCFCStock := 400000,attributableToAnotherCarriedAsset := 100000}
  {items := [other,shares],selected := 1,completeRegulatedArrangementsAffiliateAndConduitFindings := true}
theorem carried_shares_exclude_duplicate_increase :
    (separateBasis338 assetWithoutForm affiliateSharesCarried).map (·.assetBasis) = some 900000 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
