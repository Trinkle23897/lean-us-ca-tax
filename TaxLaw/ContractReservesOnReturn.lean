import TaxLaw.AssetsOfLifeCarrier
import TaxLaw.ReserveMovementsReading

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure PolicyReturn where
  beforeReserveAndAssetCorrections : DomesticLifeYear
  sheet : ReserveSheet
  variableAccount : Option VariableInsurer
  modifiedAccount : Option GuaranteedContract
  allEffectsInSameReserveAndContractsVerified : Bool
  deriving Repr, FromJson, ToJson
structure ValuedPolicyTax where
  signedReserveMovementCents : Int
  assetBasis : Option Nat
  returnOfCarrier : DomesticLifeBill
  deriving Repr, DecidableEq, ToJson

def canJoinSheet (x : ReserveSheet) :=
  sheetSupported x && x.newBasisForPriorContracts.isNone && x.remaining481WhenCeasesNextYear.isNone &&
    otherReserves807 x.opening % 100 == 0 && otherReserves807 x.closing % 100 == 0 &&
    foreignReserveFloor x.openContract == 0 && foreignReserveFloor x.closeContract == 0
def accountSupported (x : PolicyReturn) :=
  let s := x.sheet
  let a := x.variableAccount
  let m := x.modifiedAccount
  x.allEffectsInSameReserveAndContractsVerified &&
    a.isSome == s.openContract.segregated817.isSome && a.isSome == s.closeContract.segregated817.isSome &&
    m.isSome == s.openContract.modifiedGuaranteed && m.isSome == s.closeContract.modifiedGuaranteed &&
    a.all (fun p => reflectsMarket p && p.reasonableUsualOrPrescribed.isSome &&
      Insurers.establishedFund (testedPolicyFund p) && Insurers.retained (testedPolicyFund p) 4 &&
      reflectedAtClose p == s.movementReflected817 && basisOfVariable p ≥ 0) &&
    m.all (fun p => Insurers.guaranteed (marketPolicy p) && p.assetHeldInAccountByLifeCarrier &&
      p.lastBusinessDayValueIfHeld.isSome)

def insurerWithReserve (x : PolicyReturn) : Option ValuedPolicyTax := do
  let s := x.sheet
  guard (canJoinSheet s && accountSupported x)
  let y := x.beforeReserveAndAssetCorrections
  let u := y.beforeSpecialDeductions
  let a := x.variableAccount
  let m := x.modifiedAccount
  let claims := (u.lifeBook.claimsAndAccruedLossesPlusTransfers : Int)-(a.map reflectedInBenefits).getD 0
  let gross := (u.lifeBook.otherIncludibleIncome : Int)+(m.map markedResult).getD 0
  guard (claims ≥ 0 && gross ≥ 0)
  let book := {u.lifeBook with
    opening := [reservePoint807 s.openContract],closing := [reservePoint807 s.closeContract],
    other807Opening := otherReserves807 s.opening / 100,other807Closing := otherReserves807 s.closing / 100,
    taxableProrationBase := s.taxExemptInterest+policyGrowth s.growth264f,
    variableAppreciationNetReflected := s.movementReflected817,
    claimsAndAccruedLossesPlusTransfers := claims.toNat,otherIncludibleIncome := gross.toNat}
  let bill ← lifeYearTax {y with beforeSpecialDeductions := {u with lifeBook := book}}
  let basis := a.map (fun p => (basisOfVariable p).toNat) <|> m.map markedBasis
  return ⟨annualChange807 s,basis,bill⟩

def valuedPolicyYearRule (k : String) (x : PolicyReturn) : Option (Resolution ValuedPolicyTax) :=
  if ["US:801","US:805","US:807","US:812","US:817","US:817A"].contains k then
    (insurerWithReserve x).map (fun r => .onlyWhen true r r) else none
theorem valuedPolicyYear_cases (k : String) (x : PolicyReturn) (r : ValuedPolicyTax) :
    resolve (valuedPolicyYearRule k) x = some r ↔ permits (valuedPolicyYearRule k) x r :=
  prescribed_effect _ _ _

def treasuryReserveYear (amount : Nat) : PolicyReturn :=
  ⟨life2025,reserveExample true,some (treasuryPolicy amount),none,true⟩
def markedReserveYear : PolicyReturn :=
  let q := reserveExample false
  let o := {q.openContract with method := .carvm,modifiedGuaranteed := true}
  let c := {q.closeContract with method := .carvm,modifiedGuaranteed := true,marketAdjustment := 270000}
  ⟨life2025,{q with openContract := o,closeContract := c},none,some guaranteedAnnuity,true⟩
set_option maxRecDepth 60000 in
theorem computed_basis_and_failed_diversification :
    (insurerWithReserve (treasuryReserveYear 90000)).map (·.assetBasis) = some (some 796000) ∧
    insurerWithReserve (treasuryReserveYear 89999) = none ∧
    (insurerWithReserve markedReserveYear).map (fun z => (z.assetBasis,z.returnOfCarrier.statement.reserveClosedCents)) =
      some (some 90000,152000000) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
