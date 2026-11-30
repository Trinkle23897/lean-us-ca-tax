import TaxLaw.SpinCompanyTests

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def shareholderRows355 (x : Division355) : List Finding :=
  let valid := divisionReady x
  let issued := x.controlled
  let d := x.shift.distributed
  let owner := adjustedOwner355 x
  let s := asSecurities owner
  let ok := qualifiedDivision x
  let excess := valid && owner.debtPrincipalReceived > owner.debtPrincipalSurrendered
  let other := Reorg.extra s
  let ordinary := ok && other == 0
  let hot := valid && !(hotStock355 x).isEmpty
  let receipt := exchangeIncome owner
  let active := (x.heldOnlyControlledInterests || activeGroup d x.distributorBusinesses) &&
    issued.all (fun t => activeGroup d t.businesses)
  let parties := valid && (x.shareholderOnStock || x.exchangesSecuritiesOfDistributor)
  let tell := instructionIf valid
  [[clause ok False (.instruction "Qualifying corporate division, subject to additional consideration."),
    clause (valid ∧ ¬ok) False (.instruction "Determine this holder's treatment under other applicable rules."),
    clause (¬valid) False (.review "Verify active groups, all issuers, the shareholder ledger, attribution, device and plans.")],
   instructionIf parties "Distribution to a qualifying shareholder or security holder.",
   instructionIf (valid && x.shareholderOnStock) "With respect to the distributor's shares.",
   instructionIf (valid && x.exchangesSecuritiesOfDistributor) "In exchange for the distributor's securities.",
   amountIf (ordinary && issued.all (fun t => controlsSnapshot t.before)) (Reorg.permitted s),
   [clause valid x.principallyDeviceForEarnings (.instruction "A subsequent sale alone, without prior arrangement, does not establish a device.")],
   instructionIf (valid && active) "The required groups are active.",
   instructionIf (valid && issued.all enoughDistributed) "Distribution meets the required size.",
   instructionIf (valid && issued.any (·.entireHoldingDelivered)) "All shares and securities of this controlled company delivered.",
   instructionIf (valid && issued.any (fun t => !t.entireHoldingDelivered && enoughDistributed t))
     "Control transferred and retention cleared by the Secretary.",
   amountIf ordinary 0,
   tell "Disregard the following transaction features for paragraph (1).",
   tell "Pro rata treatment is immaterial.", tell "Stock surrender is immaterial.",
   tell "A D reorganization plan is optional.",
   instructionIf excess "Apply the excess-principal restriction.",
   amountIf excess (owner.debtPrincipalReceived-owner.debtPrincipalSurrendered),
   amountIf (excess && owner.debtPrincipalSurrendered == 0) owner.debtPrincipalReceived,
   instructionIf hot "Keep recently acquired stock for paragraph (1)(D).",
   instructionIf hot "Acquired within five years.",
   instructionIf hot "Recognized gain or loss in whole or part.",
   amountIf hot (movedOutOfStock x),
   amountIf valid owner.accruedSinceAcquisition,
   amountIf (valid && changedPreference owner) s.preferredChangeFairValue,
   [clause (ok ∧ other > 0) False (.dollars other),
    clause (ok ∧ handled301 owner) False (.dollars (amount301 owner)),
    clause (ok ∧ ¬handled301 owner) False (.dollars receipt.1),
    clause (ok ∧ ¬handled301 owner) False (.dollars receipt.2)],
   amountIf valid s.accruedInterestNotIncluded]
def issuerRows355 (x : Division355) : List Finding :=
  let yes := qualifiedDivision x && !x.partOfReorganization
  let later := Reorg.notQualifiedProperty (changeAfterPlan x.shift)
  let nonqual := taxableOrdinaryLots x ++ (if later then revocable355 x else [])
  let gain := issuerTaxable355 x
  let up := yes && gain > 0
  [[clause yes (gain > 0) (.dollars 0),
    clause (qualifiedDivision x ∧ x.partOfReorganization) False (.instruction "Apply §361(c) to the corporate distribution.")],
   instructionIf up "Appreciated nonqualified property.",
   amountIf yes ((nonqual.map (·.market)).sum),
   amountIf up ((nonqual.map lotAppreciation).sum),
   amountIf up gain,amountIf (yes && !later) (((revocable355 x).map (·.market)).sum),
   amountIf yes ((nonqual.map (fun a => max a.market a.liabilities)).sum),
   instructionIf yes "Sections 311 and 336(a) do not govern this distribution."]
def divisionRows (x : Division355) : List Finding :=
  let ready := divisionReady x
  let ok := qualifiedDivision x
  let d := x.shift.distributed
  shareholderRows355 x ++
    activityRows355 d x.distributorBusinesses (x.controlled.map (·.businesses)) x.heldOnlyControlledInterests ready ++
    issuerRows355 x ++ purchaseRows355 x.shift ok ++ acquisitionRows355 x.shift ok ++
    investmentRows355 (assetSchedules355 x) ready ++ reitRows355 d (x.controlled.map (·.reit)) ready
inductive SpinCase where
  | divide355 (event : Division355)
  deriving Repr, FromJson, ToJson
def controlledDistribution : SpinCase → Plan Effect
  | .divide355 x => ⟨"US:355",divisionRows x⟩
abbrev divisionAndAcquisitionRule := readPlan controlledDistribution
theorem divisionAndAcquisition_cases (k : String) (q : SpinCase) (v : Judgments Effect) :
    resolve (divisionAndAcquisitionRule k) q = some v ↔ permits (divisionAndAcquisitionRule k) q v :=
  prescribed_effect _ _ _

-- One common-stock distribution. Use Reorg.separate on the uniform
-- federal-basis case, then replace state issuer gain and investor
-- basis and recompute actual company taxes, including the deduction.
structure SpinReturns where
  event : Division355
  ownerRetainedMarket : Nat
  stateIssuerBasis : Nat
  stateOwnerBasisCents : Nat
  firm : Corp.Corporation2025
  otherFederalStateRulesAndValuesConfirmed : Bool
  deriving Repr, FromJson, ToJson
structure SpunBasis where
  issuerGain : Nat
  shareholderGain : Nat
  retainedCents : Nat
  distributedCents : Nat
  deriving Repr, ToJson, DecidableEq
structure SpunCompany where
  recognizedOnPlan : Bool
  federal : SpunBasis
  california : SpunBasis
  company : CompanyTaxes
  deriving Repr, ToJson, DecidableEq
def issuerAndStockholder (z : SpinReturns) : Option SpunCompany := do
  let x := z.event
  let [target] := x.controlled | none
  let [asset] := x.issuerDistributions | none
  let o := x.owner
  guard (z.otherFederalStateRulesAndValuesConfirmed && qualifiedDivision x && !x.partOfReorganization &&
    x.shareholderOnStock && !x.exchangesSecuritiesOfDistributor && o.debtPrincipalSurrendered == 0 &&
    o.process == .separationDistribution && o.oldOrdinaryStockOrRight &&
    !o.inExchangeFor306Stock && !o.compensation && !o.gift && o.preferredOrRight.isNone &&
    o.moneyAndOther+o.accruedSinceAcquisition+o.debtMarketValue+o.eligibleRightsWithoutPrincipal == 0 &&
    asset.kind == .controlledStock && asset.liabilities == 0 && asset.marketForHolder == o.receivedOrdinaryStock &&
    !recentTaxableStock x.shift.distributed asset && x.shift.issuerGainLimitUnderRegulation.isNone)
  let us : Reorg.Spin :=
    ⟨standAlone355 x target,changeAfterPlan x.shift,asset.issuerBasis,asset.market,
     o.surrenderedBasis*100,z.ownerRetainedMarket*100,asset.marketForHolder*100,z.firm,true⟩
  let trial ← (Reorg.separate us).toOption
  let state := {us with groupCostOfSeparatedShares := z.stateIssuerBasis,ownerOldBasisCents := z.stateOwnerBasisCents}
  let caGain := Reorg.issuerSpin state
  let allocated := Reorg.allocateSpin state
  let company ← (Corp.calculate (Payout.gainCompany z.firm trial.issuerGain caGain)).toOption
  return ⟨trial.corporateRecognition,
    ⟨trial.issuerGain,trial.stockholderRecognizes,trial.retainedCents,trial.obtainedCents⟩,
    ⟨caGain,trial.stockholderRecognizes,z.stateOwnerBasisCents-allocated,allocated⟩,companyTaxLines company⟩
def spinAndTaxRule (k : String) (z : SpinReturns) : Option (Resolution SpunCompany) :=
  if ["US:355","US:358","17321","24451"].contains k then
    (issuerAndStockholder z).map fun y => .onlyWhen true y y else none
theorem spinAndTax_cases (k : String) (q : SpinReturns) (v : SpunCompany) :
    resolve (spinAndTaxRule k) q = some v ↔ permits (spinAndTaxRule k) q v :=
  prescribed_effect _ _ _
def splitOffExample (bp : Nat) : SpinReturns :=
  ⟨operatingDivision bp,75000,520000,6200000,Cases.company,true⟩
def twoStockSchedules (bp : Nat) :=
  (issuerAndStockholder (splitOffExample bp)).map fun r => (r.federal,r.california)
theorem half_changes_issuer_only :
    twoStockSchedules 4999 = some (⟨0,0,4500000,1500000⟩,⟨0,0,4650000,1550000⟩) ∧
    twoStockSchedules 5000 = some (⟨400000,0,4500000,1500000⟩,⟨380000,0,4650000,1550000⟩) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
