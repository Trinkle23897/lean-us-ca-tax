import TaxLaw.ShareQualification

namespace TaxLaw.CorporateEarningsLaw
open Lean

inductive AcquisitionRule where
  | controlled | shareholderContribution | otherContributor | reorganization
  deriving Repr, FromJson, ToJson, DecidableEq
structure CrossCollateral where
  debt : Nat
  otherCollateralOutside : Nat
  noTaxOnGain : Bool
  amountProtectedFromGain : Nat
  regulatoryException : Bool
  deriving Repr, FromJson, ToJson

-- One lot per asset. Where a partnership transfers property the
-- non-taxable share is the combined fraction of the partners qualifying
-- immediately before transfer, with basis and value proportional.
-- Market value excludes any §7701(g) adjustment. Use .controlled for
-- transfers described in both §351 and a plan of reorganization.
structure CorporateLot where
  rule : AcquisitionRule
  transferor : Nat
  market : Nat
  oldBasis : Nat
  gainApartFromDebt : Nat := 0
  assumedDebtGain : Nat := 0
  nonrecourseAlsoSecuredOutside : Option CrossCollateral := none
  securityOfPartyAcquired : Bool := false
  considerationIncludesAcquirerOrParentSecurity : Bool := false
  untaxedBefore : Bool := false
  untaxedPartnersBP : Option Nat := none
  taxableAfter : Bool := true
  deriving Repr, FromJson, ToJson
def carry362a (a : CorporateLot) :=
  a.rule == .controlled || a.rule == .shareholderContribution || a.rule == .otherContributor
def carry362b (a : CorporateLot) :=
  a.rule == .reorganization &&
    (!a.securityOfPartyAcquired || a.considerationIncludesAcquirerOrParentSecurity)
def ratableDebt (a : CorporateLot) (d : CrossCollateral) :=
  a.assumedDebtGain > 0 && d.noTaxOnGain && !d.regulatoryException
def deemedLiability (a : CorporateLot) (d : CrossCollateral) :=
  d.debt*a.market/(a.market+d.otherCollateralOutside)
def debtGain362 (a : CorporateLot) :=
  match a.nonrecourseAlsoSecuredOutside with
  | some d =>
    if ratableDebt a d then deemedLiability a d-d.amountProtectedFromGain else a.assumedDebtGain
  | none => a.assumedDebtGain
def initialBasis362 (a : CorporateLot) :=
  if a.rule == .otherContributor then 0 else
    let basis := a.oldBasis+a.gainApartFromDebt
    basis + min (debtGain362 a) (a.market-basis)
def importFraction (a : CorporateLot) :=
  if a.taxableAfter then a.untaxedPartnersBP.getD (if a.untaxedBefore then 10000 else 0) else 0
def coveredLot (a : CorporateLot) :=
  (carry362a a || carry362b a) && a.untaxedPartnersBP.all (· ≤ 10000) &&
    a.nonrecourseAlsoSecuredOutside.all (fun d =>
      !ratableDebt a d || (a.market+d.otherCollateralOutside > 0 &&
        d.debt*a.market % (a.market+d.otherCollateralOutside) == 0))
theorem debt_increase_capped (a : CorporateLot) :
    initialBasis362 a ≤ max (a.oldBasis + a.gainApartFromDebt) a.market := by
  unfold initialBasis362; split <;> (try dsimp only) <;> omega

-- Keep exact products in units of 1/10000 dollar until allocating the
-- final reduction. Importation pools all transferors. Duplication is
-- then tested separately for each transferor under Reg. §1.362-4.
def netImport (lots : List CorporateLot) :=
  (lots.map (fun a => importFraction a * initialBasis362 a)).sum -
    (lots.map (fun a => importFraction a * a.market)).sum
def afterImport (imports : Bool) (a : CorporateLot) :=
  let share := if imports then importFraction a else 0
  a.market*share + initialBasis362 a*(10000-share)
theorem taxable_fraction_survives (a : CorporateLot) :
    afterImport true a = a.market*importFraction a + initialBasis362 a*(10000-importFraction a) ∧
    afterImport false a = initialBasis362 a*10000 := by simp [afterImport]

structure BasisPool where
  lots : List CorporateLot
  selected : Nat
  -- Election and §1.362-4(c) exception refer to the selected transferor.
  lossEliminatedOrOutsideUSException : Bool := false
  irrevocableElectionByBoth : Bool := false
  shareBasisBeforeElection : Nat := 0
  shareValue : Nat := 0
  allLotsAndCurrentRegulationsConfirmed : Bool
  deriving Repr, FromJson, ToJson
def selectedLot (p : BasisPool) :=
  (p.lots[p.selected]?).getD {rule := .controlled,transferor := 0,market := 0,oldBasis := 0}
def thisOwner (p : BasisPool) := p.lots.filter (fun a => a.transferor == (selectedLot p).transferor)
def importApplied (p : BasisPool) : Bool := netImport p.lots > 0
def postImport (p : BasisPool) := afterImport (importApplied p)
def grossLoss (p : BasisPool) (a : CorporateLot) := postImport p a-a.market*10000
def lossPool (p : BasisPool) := ((thisOwner p).map (grossLoss p)).sum
def totalBasis (p : BasisPool) := ((thisOwner p).map (postImport p)).sum
def totalAssetValue (p : BasisPool) := ((thisOwner p).map (·.market)).sum
def duplicateLoss (p : BasisPool) :=
  if carry362a (selectedLot p) && !p.lossEliminatedOrOutsideUSException then
    totalBasis p - totalAssetValue p*10000 else 0
def shareAfterElection (p : BasisPool) :=
  p.shareBasisBeforeElection*10000 - if p.irrevocableElectionByBoth then duplicateLoss p else 0
def validBasisPool (p : BasisPool) :=
  p.allLotsAndCurrentRegulationsConfirmed && p.selected < p.lots.length && p.lots.all coveredLot &&
    p.lots.all (fun a => (a.rule == .otherContributor) == ((selectedLot p).rule == .otherContributor)) &&
    (thisOwner p).all (fun a => carry362a a == carry362a (selectedLot p)) &&
    (!p.irrevocableElectionByBoth || duplicateLoss p == 0 ||
      (duplicateLoss p ≤ p.shareBasisBeforeElection*10000 && shareAfterElection p ≤ p.shareValue*10000))
def assetSideLoss (p : BasisPool) :=
  if p.irrevocableElectionByBoth then 0 else duplicateLoss p
def assetReduction (p : BasisPool) :=
  (assetSideLoss p * grossLoss p (selectedLot p),10000 * max 1 (lossPool p))
def basisOfSelected (p : BasisPool) :=
  (postImport p (selectedLot p)*max 1 (lossPool p) - (assetReduction p).1,(assetReduction p).2)
theorem one_side_only (p : BasisPool) (funded : duplicateLoss p ≤ p.shareBasisBeforeElection*10000) :
    assetSideLoss p + (p.shareBasisBeforeElection*10000 - shareAfterElection p) = duplicateLoss p := by
  cases h : p.irrevocableElectionByBoth <;> simp [assetSideLoss,shareAfterElection,h] <;> omega

def assetBasisSample (owner before price : Nat) : CorporateLot :=
  {rule := .controlled,transferor := owner,market := price,oldBasis := before}
def mixedBases : BasisPool :=
  {lots := [assetBasisSample 0 180 100, assetBasisSample 0 140 100, assetBasisSample 0 40 100,
     {assetBasisSample 1 200 100 with untaxedBefore := true},
     {assetBasisSample 2 40 60 with untaxedBefore := true}],
   selected := 0,shareBasisBeforeElection := 360,shareValue := 300,allLotsAndCurrentRegulationsConfirmed := true}
def exactLotBasis (p : BasisPool) (amount : Nat) :=
  validBasisPool p && (basisOfSelected p).1 == amount * (basisOfSelected p).2
theorem two_basis_pools :
    exactLotBasis mixedBases 140 ∧ exactLotBasis {mixedBases with selected := 1} 120 ∧
    exactLotBasis {mixedBases with selected := 2} 40 ∧ exactLotBasis {mixedBases with selected := 3} 100 ∧
    exactLotBasis {mixedBases with selected := 4} 60 ∧
    exactLotBasis {mixedBases with irrevocableElectionByBoth := true} 180 ∧
    shareAfterElection {mixedBases with irrevocableElectionByBoth := true} = 300*10000 :=
  by decide +kernel
def sharedRoof : CorporateLot :=
  {assetBasisSample 0 40 100 with
   assumedDebtGain := 60,nonrecourseAlsoSecuredOutside := some ⟨100,100,true,40,false⟩}
theorem untaxed_noncash_debt :
    coveredLot sharedRoof ∧ initialBasis362 sharedRoof = 50 ∧
    initialBasis362 {sharedRoof with nonrecourseAlsoSecuredOutside := none} = 100 ∧
    initialBasis362 {sharedRoof with rule := .otherContributor} = 0 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
