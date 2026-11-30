import TaxLaw.SubsidiaryLiquidation
import TaxLaw.AcquiringCompanyBasis
import TaxLaw.LiquidatingDistributionEffects

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Split lots where necessary. Document the source of a traced
-- basis and the loss attributable to that source on acquisition.
structure ContributedLoss where
  acquired351OrAsCapital : Date
  basisAfterAcquisition : Nat
  marketThen : Nat
  subsequentLinkedAsset : Bool := false
  principalPurpose : Bool := false
  exceptionToPresumption : Bool := false
  deriving Repr, FromJson, ToJson
inductive EndingPayment where
  | equity
  | debt (owedAtAdoption : Bool) (amount basis : Nat)
  | sale (amountRealized : Nat)
  deriving Repr, FromJson, ToJson, DecidableEq
structure UnrelatedUseEnded where
  firstDispositionOrCessation : Date
  cessation : Bool
  realizedOrDeemedValue : Nat
  basisAtExit : Nat
  deriving Repr, FromJson, ToJson
structure EndingParcel where
  id : Nat
  on : Date
  paid : EndingPayment := .equity
  value : Nat
  basis : Nat
  liabilities : Nat := 0
  related267 : Bool := false
  proRata : Bool := false
  origin : Option ContributedLoss := none
  approvedPriorYearInclusionInstead : Bool := false
  immediateTaxable511aUse : Bool := false
  exit : Option UnrelatedUseEnded := none
  overridingRecognition367e897OrOther : Bool := false
  untaxedBefore : Bool := false
  taxableAfter : Bool := true
  valueUnderReg13623 : Option Nat := none
  deriving Repr, FromJson, ToJson
inductive RecipientExemption where
  | taxable | cooperative521 | organization511a2 | anotherExempt
  deriving DecidableEq, Repr, FromJson, ToJson
structure EndingAssets where
  owner : EndingOwner
  another332Parent : Bool := false
  exempt : RecipientExemption := .taxable
  properties : List EndingParcel
  index : Nat
  -- All received assets, relevant tax and reference-basis portions,
  -- foreign recognition and other regulatory overrides are established.
  allItemsAndRegimesChecked : Bool
  deriving Repr, FromJson, ToJson

def actualSale336 (a : EndingParcel) :=
  match a.paid with | .sale _ => true | _ => false
def oldDebt337 (a : EndingParcel) :=
  match a.paid with | .debt pred .. => pred | _ => false
def capturedLoss (p : WindupDates) (c : ContributedLoss) :=
  !c.exceptionToPresumption && (anniversaryBefore p.adopted 2).stamp < c.acquired351OrAsCapital.stamp
def parcelFacts (p : WindupDates) (a : EndingParcel) : Reorg.TerminalProperty :=
  let recent := a.origin.any (fun c =>
    (anniversaryBefore a.on 5).stamp < c.acquired351OrAsCapital.stamp)
  let purpose := a.origin.any (fun c => c.principalPurpose || capturedLoss p c)
  let built := (a.origin.map (fun c => c.basisAfterAcquisition-c.marketThen)).getD 0
  match a.paid with
  | .sale amount => ⟨amount,a.basis,0,false,true,recent,purpose,built⟩
  | _ => ⟨a.value,a.basis,a.liabilities,a.related267,a.proRata,recent,purpose,built⟩
def parcelOwner (x : EndingAssets) (a : EndingParcel) : Reorg.Owner :=
  {endingPerson x.owner with
    exemptOtherThan521 := x.exempt == .organization511a2 || x.exempt == .anotherExempt,
    usedImmediatelyFor511 := x.exempt == .organization511a2 && a.immediateTaxable511aUse}
def parentPayment (a : EndingParcel) (parent : Bool) :=
  parent && (a.paid == .equity || oldDebt337 a)
def protectedPayment (x : EndingAssets) (a : EndingParcel) (parent : Bool) :=
  !a.overridingRecognition367e897OrOther &&
    Reorg.upstream (parentPayment a parent) (parcelOwner x a)
def taxableAtEnd (x : EndingAssets) (a : EndingParcel) (parent : Bool) :=
  Reorg.issuerRecognition (parcelFacts x.owner.dates a) (protectedPayment x a parent)
    (x.another332Parent && a.paid == .equity)
def importedAtEnd (x : EndingAssets) (parent : Bool) (a : EndingParcel) : CorporateLot :=
  let carry := parentPayment a parent
  let usual := Reorg.receivedBasis (parcelFacts x.owner.dates a) carry (taxableAtEnd x a parent != 0) false
  {rule := .reorganization,transferor := 0,market := a.valueUnderReg13623.getD a.value,
   oldBasis := usual,untaxedBefore := carry && a.untaxedBefore,taxableAfter := a.taxableAfter}
def validEndingParcel (p : WindupDates) (a : EndingParcel) :=
  a.on.valid && a.on.stamp ≤ p.through.stamp && (actualSale336 a || p.first.stamp ≤ a.on.stamp) &&
    a.origin.all (fun c =>
      c.acquired351OrAsCapital.valid && c.acquired351OrAsCapital.stamp ≤ a.on.stamp &&
      (anniversaryBefore a.on 5).valid && (anniversaryBefore p.adopted 2).valid) &&
    a.exit.all (fun e => e.firstDispositionOrCessation.valid && a.on.stamp ≤ e.firstDispositionOrCessation.stamp) &&
    (!a.approvedPriorYearInclusionInstead || (actualSale336 a && a.on.stamp < p.adopted.stamp))
def exemptRecapture (x : EndingAssets) (a : EndingParcel) (parent : Bool) : Nat :=
  let f := parcelFacts x.owner.dates a
  let r : EntityIncomeLaw.UsingForUBIT :=
    ⟨parcelOwner x a,protectedPayment x a parent,a.exit.isSome,
      (Reorg.issuerRecognition f false false).toNat,
      (a.exit.map (fun e => e.realizedOrDeemedValue-e.basisAtExit)).getD 0⟩
  (EntityIncomeLaw.exemptionCatchUp r).2

structure EndingPostings where
  parent : Bool
  provisional : Bool
  shelter337 : Bool
  subsidiaryGain : Int
  planYearIncome : Nat
  parentDebtGain : Int
  aggregateImportLoss : Nat
  ownerBasis : Option Nat
  unrelatedIncomeOnExit : Nat
  deriving DecidableEq, Repr, ToJson
def postEnding (x : EndingAssets) : Option EndingPostings := do
  let a ← x.properties[x.index]?
  let p := x.owner.dates
  let r ← receiptAtEnd x.owner
  let parent := enjoys332 r.characterization
  let ids := x.properties.map (·.id)
  guard (x.allItemsAndRegimesChecked && r.characterization != .other && r.characterization != .see301 &&
    !(parent && x.another332Parent) &&
    (actualSale336 a || a.on.stamp == p.on.stamp) &&
    ids.eraseDups.length == ids.length && x.properties.all (validEndingParcel p))
  let debtGain ← match a.paid with
    | .debt owed amount cost =>
      if owed && parent then some ((amount:Int)-cost) else none
    | _ => some 0
  let importLot := importedAtEnd x parent
  let imported := netImport (x.properties.map importLot) / 10000
  let basis := if actualSale336 a then none
    else some (afterImport (imported > 0) (importLot a) / 10000)
  let income := taxableAtEnd x a parent
  let f := parcelFacts p a
  let recovery := if a.approvedPriorYearInclusionInstead then
    (income - Reorg.issuerRecognition {f with acquiredToRecognizeLossIncludingPresumption := false}
      false false).toNat else 0
  return ⟨parent,r.provisional,protectedPayment x a parent,income-recovery,recovery,debtGain,
           imported,basis,exemptRecapture x a parent⟩
theorem cash_sale_outside_parent_shelter (x : EndingAssets) (a : EndingParcel)
    (n : Nat) (parent : Bool) (h : a.paid = .sale n) :
    protectedPayment x a parent = false := by
  simp [protectedPayment,Reorg.upstream,parentPayment,oldDebt337,h]
def parcelToOwner (votes : Nat) (a : EndingParcel) : EndingAssets :=
  {owner := windingParent votes,properties := [a],index := 0,allItemsAndRegimesChecked := true}
def windingSite : EndingParcel :=
  {id := 1,on := singleWindup.on,value := 80000,basis := 40000,related267 := true}
def debtToParent (old : Bool) : EndingAssets :=
  let transfer := {windingSite with id := 2,paid := .debt old 80000 63000}
  {parcelToOwner 8000 transfer with properties := [transfer,windingSite]}
theorem old_debt_gain_stays_with_creditor :
    (postEnding (debtToParent true)).map (fun r => (r.subsidiaryGain,r.parentDebtGain,r.ownerBasis)) =
        some (0,17000,some 40000) ∧ postEnding (debtToParent false) = none := by decide +kernel
def taxableUse (started : Bool) : EndingAssets :=
  let parcel := {windingSite with
    immediateTaxable511aUse := started,exit := some ⟨⟨2026,5,1⟩,true,95000,40000⟩}
  {parcelToOwner 8000 parcel with exempt := .organization511a2}
def taxOnUse (x : EndingAssets) :=
  (postEnding x).map (fun r => (r.subsidiaryGain,r.ownerBasis,r.unrelatedIncomeOnExit))
theorem cessation_caps_unrelated_income :
    taxOnUse (taxableUse true) = some (0,some 40000,40000) ∧
    taxOnUse (taxableUse false) = some (40000,some 80000,0) ∧
    taxOnUse {taxableUse false with exempt := .cooperative521} = some (0,some 40000,0) :=
  by decide +kernel
def tracedLoss (d : Date) (sale : Bool) : EndingAssets :=
  let contribution : ContributedLoss := ⟨d,110000,90000,true,false,false⟩
  let parcel := {windingSite with
    proRata := true,basis := 110000,origin := some contribution,
    paid := if sale then .sale 80000 else .equity}
  let cash := {windingSite with id := 2,basis := 80000}
  {parcelToOwner 7999 parcel with properties := if sale then [parcel,cash] else [parcel]}
def lossAtEnd (x : EndingAssets) := (postEnding x).map (·.subsidiaryGain)
theorem two_and_five_year_windows :
    lossAtEnd (tracedLoss ⟨2020,12,31⟩ false) = some (-30000) ∧
    lossAtEnd (tracedLoss ⟨2021,1,1⟩ false) = some 0 ∧
    lossAtEnd (tracedLoss ⟨2023,3,31⟩ true) = some (-30000) ∧
    lossAtEnd (tracedLoss ⟨2023,4,1⟩ true) = some (-10000) := by decide +kernel

-- Reg. §1.334-1(b)(3) measures each item on receipt and pools
-- only importation items when the last distribution occurs.
def pooledEnding (high index : Nat) : EndingAssets :=
  let a := {windingSite with value := 30000,basis := 40000,untaxedBefore := true}
  let b := {a with id := 2,value := 20000,basis := high}
  let c := {windingSite with id := 3,value := 30000,basis := 80000}
  {parcelToOwner 8000 a with properties := [a,b,c],index}
def remainingAfterImport (n i : Nat) := (postEnding (pooledEnding n i)).bind (·.ownerBasis)
theorem net_import_loss_rebases_only_imported_assets :
    remainingAfterImport 10000 0 = some 40000 ∧ remainingAfterImport 10001 0 = some 30000 ∧
    remainingAfterImport 10001 1 = some 20000 ∧ remainingAfterImport 10001 2 = some 80000 :=
  by decide +kernel
theorem encumbrance_floor_is_not_receipt_basis :
    let land := {windingSite with liabilities := 90000}
    let cash := {windingSite with id := 2,basis := 90000,value := 90000}
    let x := {parcelToOwner 7999 land with properties := [land,cash]}
    taxOnUse x = some (50000,some 80000,0) := by decide +kernel
def minorityLoss (succeeds : Bool) : EndingAssets :=
  let parcel := {windingSite with basis := 110000,related267 := false}
  {parcelToOwner 2000 parcel with
    owner := {windingParent 2000 with parentHistory := [⟨singleWindup.adopted,simpleOwners 2000 2000⟩]},
    another332Parent := succeeds}
theorem minority_loss_depends_on_another_parent :
    lossAtEnd (minorityLoss true) = some 0 ∧
    lossAtEnd (minorityLoss false) = some (-30000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
