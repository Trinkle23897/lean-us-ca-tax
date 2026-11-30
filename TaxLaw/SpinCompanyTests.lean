import TaxLaw.SpinOperatingHistory
import TaxLaw.CompanyAndInvestorAmounts

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

structure DistributedCompany where
  before : ControlSnapshot
  delivered : ControlSnapshot
  entireHoldingDelivered : Bool
  retentionCleared : Bool
  businesses : List BusinessLine355
  assets : SpinPortfolio
  reit : ReitSeparation := {}
  deriving Repr, FromJson, ToJson
def enoughDistributed (s : DistributedCompany) :=
  s.entireHoldingDelivered || (s.retentionCleared && controlsSnapshot s.delivered)
def validDistributedCompany (day : Date) (s : DistributedCompany) :=
  let a := s.before
  let b := s.delivered
  powerValid a && powerValid b && b.combinedVotesBP ≤ a.combinedVotesBP &&
    b.countsByNonvotingClassBP.length == a.countsByNonvotingClassBP.length &&
    (b.countsByNonvotingClassBP.zip a.countsByNonvotingClassBP).all (fun p => p.1 ≤ p.2) &&
    (!s.entireHoldingDelivered || (a.combinedVotesBP == b.combinedVotesBP &&
      a.countsByNonvotingClassBP == b.countsByNonvotingClassBP)) &&
    s.businesses.all (validLine day) && validSpinPortfolio s.assets && validReitSpin day s.reit

inductive Delivery355 where
  | controlledStock | controlledSecurity | other
  deriving Repr, FromJson, ToJson, DecidableEq
structure SeparationLot where
  kind : Delivery355
  market : Nat
  issuerBasis : Nat
  liabilities : Nat
  marketForHolder : Nat
  taxablePurchaseOfControlledStock : Option Date := none
  qualifiedGroupStockException : Bool := false
  ordinarilyQualifiesUnder361 : Bool := false
  deriving Repr, FromJson, ToJson
def recentTaxableStock (d : Date) (s : SeparationLot) :=
  s.kind == .controlledStock && s.taxablePurchaseOfControlledStock.any (insideFive d) &&
    !s.qualifiedGroupStockException
def ordinaryQualified (reorganization : Bool) (d : Date) (s : SeparationLot) :=
  if reorganization then s.ordinarilyQualifiesUnder361
  else s.kind != .other && !recentTaxableStock d s
def lotAppreciation (s : SeparationLot) := max s.market s.liabilities - s.issuerBasis

-- There may be several controlled companies. Test their businesses,
-- assets and all control interests, then apply this owner's treatment
-- and the issuer gain calculation to the entered distribution ledger.
-- Any nonqualifying acquired stock reported in the ledger is included
-- in receivedOrdinaryStock, not already counted as other property.
structure Division355 where
  shift : ShiftAnalysis
  distributorBusinesses : List BusinessLine355
  heldOnlyControlledInterests : Bool
  distributorPortfolio : SpinPortfolio
  controlled : List DistributedCompany
  issuerDistributions : List SeparationLot
  owner : ReorganizedOwner
  shareholderOnStock : Bool
  exchangesSecuritiesOfDistributor : Bool
  purposeContinuityPlanAndDeviceFactsEstablished : Bool
  principallyDeviceForEarnings : Bool
  partOfReorganization : Bool
  deriving Repr, FromJson, ToJson
def hotStock355 (x : Division355) :=
  x.issuerDistributions.filter (recentTaxableStock x.shift.distributed)
def movedOutOfStock (x : Division355) := ((hotStock355 x).map (·.marketForHolder)).sum
def adjustedOwner355 (x : Division355) : ReorganizedOwner :=
  let h := movedOutOfStock x
  {x.owner with
   moneyAndOther := x.owner.moneyAndOther+h,receivedOrdinaryStock := x.owner.receivedOrdinaryStock-h}
def assetSchedules355 (x : Division355) :=
  x.distributorPortfolio :: x.controlled.map (·.assets)
def divisionReady (x : Division355) :=
  let d := x.shift.distributed
  x.purposeContinuityPlanAndDeviceFactsEstablished && d.year == 2025 && validShift x.shift &&
    x.distributorBusinesses.all (validLine d) && validSpinPortfolio x.distributorPortfolio &&
    !x.controlled.isEmpty && x.controlled.all (validDistributedCompany d) && !x.issuerDistributions.isEmpty &&
    x.issuerDistributions.all (fun s => s.marketForHolder ≤ s.market &&
      s.taxablePurchaseOfControlledStock.all (fun t => s.kind == .controlledStock && t.valid && t.stamp ≤ d.stamp)) &&
    movedOutOfStock x ≤ x.owner.receivedOrdinaryStock && separating x.owner.process &&
    ownerDeterminate (adjustedOwner355 x)
def spinOperations (day : Date) (ds : List BusinessLine355) : Reorg.Operations :=
  -- A passing line establishes at least 60 complete months.
  ⟨activeGroup day ds,60,false⟩
def standAlone355 (x : Division355) (s : DistributedCompany) : Reorg.Separation :=
  let date := x.shift.distributed
  let rate := maximumInvestment (assetSchedules355 x)
  let permitsOwner := (x.shareholderOnStock || x.exchangesSecuritiesOfDistributor) &&
    ownerEligible356 (adjustedOwner355 x)
  ⟨permitsOwner,s.before.combinedVotesBP,s.before.countsByNonvotingClassBP,s.entireHoldingDelivered,
    s.delivered.combinedVotesBP,s.delivered.countsByNonvotingClassBP,s.retentionCleared,
    x.principallyDeviceForEarnings,x.heldOnlyControlledInterests,spinOperations date x.distributorBusinesses,
    spinOperations date s.businesses,barredF x.shift,s.reit.eitherAReit,reitAllowed date s.reit,rate.1,rate.2⟩
def qualifiedDivision (x : Division355) :=
  divisionReady x && x.controlled.all (fun s => Reorg.permitted355 (standAlone355 x s))
def wouldQualify (x : Division355) := ordinaryQualified x.partOfReorganization x.shift.distributed
def taxableOrdinaryLots (x : Division355) :=
  x.issuerDistributions.filter (fun s => !wouldQualify x s)
def revocable355 (x : Division355) :=
  x.issuerDistributions.filter (fun s => wouldQualify x s && s.kind != .other)
def taxablePlanGain (x : Division355) :=
  let amount := ((revocable355 x).map lotAppreciation).sum
  if affectedD x.shift then amount else if affectedE x.shift then
    min amount (x.shift.issuerGainLimitUnderRegulation.getD amount) else 0
def issuerTaxable355 (x : Division355) :=
  ((taxableOrdinaryLots x).map lotAppreciation).sum + taxablePlanGain x
theorem issuer_disqualification_once (x : Division355) :
    taxablePlanGain x ≤ ((revocable355 x).map lotAppreciation).sum := by
  unfold taxablePlanGain; dsimp only; split <;> (try split) <;> omega
theorem moving_stock_preserves_total (x : Division355) (h : movedOutOfStock x ≤ x.owner.receivedOrdinaryStock) :
    (adjustedOwner355 x).moneyAndOther+(adjustedOwner355 x).receivedOrdinaryStock =
      x.owner.moneyAndOther+x.owner.receivedOrdinaryStock := by simp only [adjustedOwner355]; omega

def operatingFirm : SpinPortfolio :=
  ⟨[{kind := .operating,fairValue := 1000000}],[],1000000,[],false⟩
def operatingDivision (bp : Nat) : Division355 :=
  let target : DistributedCompany :=
    ⟨⟨10000,[]⟩,⟨10000,[]⟩,true,false,[ordinaryBusiness],operatingFirm,{}⟩
  let owner : ReorganizedOwner := {
    process := .separationDistribution,partyAndPlanOrQualifiedDistribution := true,surrenderedBasis := 60000,
    oldOrdinaryStockOrRight := true,receivedOrdinaryStock := 25000,matchedLotAndValuationsConfirmed := true}
  let assets : SeparationLot := ⟨.controlledStock,900000,500000,0,25000,none,false,true⟩
  let plan : ShiftAnalysis := {timedShift spinDay bp with secretaryNotified := some ⟨2026,3,4⟩}
  ⟨plan,[ordinaryBusiness],false,operatingFirm,[target],[assets],owner,true,false,true,false,false⟩
theorem persons_and_corporation :
    qualifiedDivision (operatingDivision 5000) ∧
    issuerTaxable355 (operatingDivision 4999) = 0 ∧ issuerTaxable355 (operatingDivision 5000) = 400000 ∧
    ¬qualifiedDivision {operatingDivision 5000 with
      shift := {(operatingDivision 5000).shift with stockDistributionWithin1504a := true}} ∧
    ¬qualifiedDivision {operatingDivision 4999 with distributorPortfolio := investmentCompanySpin 2000} :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
