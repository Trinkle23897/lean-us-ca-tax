import TaxLaw.PrivateActivity

namespace TaxLaw.Alt
open Lean SourceReading
open California (Date)

def taxDepletion (under613Ac : Bool) (deductible beforeCurrentBasis : Nat) :=
  if under613Ac then 0 else deductible-beforeCurrentBasis

structure FieldCosts where
  gross : Nat
  deductionsRefigured : Nat
  productiveCostsAfter59e : Nat
  amortized120orPermittedDepletion : Nat

def drilling (z : FieldCosts) :=
  let excess := z.productiveCostsAfter59e-z.amortized120orPermittedDepletion
  let income := z.gross-(z.deductionsRefigured-excess)
  excess - (65*income+50)/100

def totalDrilling (o g : FieldCosts) (integrated : Bool) (beforeIndependentAndAltLoss : Int) :=
  drilling g + (drilling o - if integrated then 0 else (40*beforeIndependentAndAltLoss.toNat+50)/100)

theorem separate_geothermal (o g : FieldCosts) (a : Int) :
    totalDrilling o g true a = drilling g + drilling o ∧
      drilling g ≤ totalDrilling o g false a ∧ totalDrilling o g false a ≤ totalDrilling o g true a := by
  simp [totalDrilling]

structure Preferences where
  depletionByProperty : List (Bool × Nat × Nat)
  oilGas : FieldCosts
  geothermal : FieldCosts
  integrated : Bool
  amtiBeforeIndependentAndNOL : Int
  privateInterest : List Bond
  proportionalShareThroughExemptDividend : Nat
  acceleratedPriorLawNotAdjusted56 : Nat
  stockExclusionBeforeCutoff1202 : Nat

def totals (p : Preferences) :=
  (p.depletionByProperty.map (fun v => taxDepletion v.1 v.2.1 v.2.2)).sum +
    totalDrilling p.oilGas p.geothermal p.integrated p.amtiBeforeIndependentAndNOL +
    (p.privateInterest.map preference57).sum+p.proportionalShareThroughExemptDividend+
    p.acceleratedPriorLawNotAdjusted56+(7*p.stockExclusionBeforeCutoff1202+50)/100

def itemsOfPreference : Article "US:57" := ⟨direct (fun _ => true) totals⟩

def insolvent (liabilities assetsFMV : Nat) := liabilities-assetsFMV

/-- All income items already refigured under §56 and §57.
    Net each farm separately. Only otherwise allowable losses
    obtained on disposing of the entire interest are released.
    Avoid overlap with amounts held by §469. -/
structure Farm where
  netAfterEarlierLoss : Int
  shelterSyndicateOrPassive : Bool
  entireInterestDisposed : Bool

def farmLoss (incorporated : Bool) (x : Farm) :=
  if incorporated || !x.shelterSyndicateOrPassive || x.entireInterestDisposed then 0
  else (-x.netAfterEarlierLoss).toNat

structure Suspended where
  incorporated : Bool
  farms : List Farm
  passiveAMTLossOutsideTheseFarms : Nat
  liabilities : Nat
  assetsFMV : Nat

def postponed (x : Suspended) :=
  x.passiveAMTLossOutsideTheseFarms+(x.farms.map (farmLoss x.incorporated)).sum

def hold (x : Suspended) := postponed x - insolvent x.liabilities x.assetsFMV

def shelter : Article "US:58" :=
  ⟨checked (fun _ => true) (fun x => x.liabilities > x.assetsFMV)
    postponed hold hold (by intros; simp [hold,insolvent]; grind)⟩

theorem insolvency_once (x : Suspended) :
    hold x + min (postponed x) (insolvent x.liabilities x.assetsFMV) = postponed x := by
  simp only [hold]; omega

theorem farm_disposal (incorporated : Bool) (x : Farm) :
    farmLoss incorporated {x with entireInterestDisposed := true} = 0 := by simp [farmLoss]

structure BondCase where
  /-- Single 42, no other adjustments or special deductions.
      Direct state or local bonds unstripped, not a possession
      or federally protected obligation, no premium, OID or
      §1411 taxable interest. Qualification facts independently
      checked including relevant dates and older versions. -/
  wage : Nat
  bonds : List Bond
  qualificationAndReturnScopeConfirmed : Bool
  deriving Repr, ToJson, FromJson

def chronology (b : Bond) :=
  match b.original,b.refunded with
  | none,none => true
  | some start,some last => start.valid && last.valid && start.stamp ≤ last.stamp && last.stamp ≤ b.current.stamp
  | _,_ => false

def validBond (b : Bond) :=
  b.current.valid && b.current.year ≤ 2025 && chronology b &&
    b.uses.proceeds > 0 && !b.strips && exempt103 b &&
    [b.uses.privateUse,b.uses.paymentOrSecurity,b.uses.privateLoansNotExcepted,
     b.uses.outputExcludingWater,b.uses.purchasesOfNonGovernmentOutputNotExcepted].all (· ≤ b.uses.proceeds)

structure TestedBond where
  eligibleFederal : Nat
  amtPreference : Nat
  stateAddition : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def bondReturn (x : BondCase) : Except String TestedBond := do
  if !x.qualificationAndReturnScopeConfirmed || x.wage < 60000 || !x.bonds.all validBond then
    throw "Review federal exemption, private use and refunding, issuer and other income"
  let amt := (x.bonds.map preference57).sum
  let other := ((x.bonds.filter (fun b => !b.caOrLocalCA)).map Bond.interest).sum
  let total := (x.bonds.map Bond.interest).sum
  let base := Loss.simpleReturn {Loss.zero with wagesOneEarner := x.wage} 0 0 0 0
  let h := {base.base.household with taxExemptInterest := total}
  let ca := {base.base.california with adjustments := {otherStateMunicipalInterest := other}}
  let q ← Personal.calculate {base with base := {base.base with household := h, california := ca},
                                        otherFederalAMTI := amt}
  return ⟨total,amt,other,q⟩

def bonds (y : Nat) (inCA : Bool) : BondCase :=
  ⟨120000,[airport y inCA],true⟩

end TaxLaw.Alt
