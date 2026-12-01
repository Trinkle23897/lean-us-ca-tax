import TaxLaw.ReviewEvidence
import TaxLaw.ThreeBeverageLevies

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open BusinessCreditsLaw (DrinkTaxReturn borderSpirits chargedDrink craftUnits)
open DrinkTaxes (baseRate countIn unitQty)
open California (Date)

/-- 27 CFR 27.41 uses wine gallons in the tax numerator and proof
    gallons in the denominator. Quantities here are in tenths. -/
structure TaxableWineComponent where
  wineGallons10 : Nat
  alcoholBps : Nat
  deriving Repr, ToJson, FromJson

structure ImportedTaxBase where
  otherProofGallons10 : Nat
  eligibleWine : List TaxableWineComponent
  eligibleFlavorProofGallons10 : Nat
  deriving Repr, ToJson, FromJson

def nearestUnit (numerator denominator : Nat) := (numerator + denominator/2) / denominator

def wineProof10 (v : TaxableWineComponent) := nearestUnit (v.wineGallons10*v.alcoholBps) 5000

-- Use the permitted common rate precision of one cent per proof gallon.
def effectiveCents (b : ImportedTaxBase) : Option Nat := do
  let flavors := b.eligibleFlavorProofGallons10
  let proof := b.otherProofGallons10 + flavors + (b.eligibleWine.map wineProof10).sum
  guard (proof > 0 && b.eligibleWine.all (fun w => 50 ≤ w.alcoholBps && w.alcoholBps ≤ 2400))
  let taxableFlavor := nearestUnit (40*flavors-proof) 40
  let wine := (b.eligibleWine.map (fun w => w.wineGallons10*baseRate w.alcoholBps .quietWine)).sum
  let numerator := (b.otherProofGallons10+taxableFlavor)*13500+wine
  return min 1350 (nearestUnit numerator (proof*10))

inductive ImportProof where
  | unrecorded
  | entryCertificate (base : ImportedTaxBase)
      (form5154OrEligibilityStatementsBeforeDetermination : Bool)
      (importerPermitAndClass : Bool) (amountsDatesAndRate : Bool) (signedUnderPenalties : Bool)
  | standard (approvedCents : Nat) (approvalDate : Date) (matchesProductAndAllLots : Bool)
      (otherImportersApproval : Bool) (otherApprovalCopyAndRequiredCertification : Bool)
  deriving Repr, ToJson, FromJson

structure ImportRecord where
  lot : DrinkTaxReturn
  entry : Date
  copyAtEntryAndAvailable : Bool
  proof : ImportProof
  deriving Repr, ToJson, FromJson

def approvedImportCents (q : ImportRecord) : Option Nat := do
  guard (q.lot.foreign && (chargedDrink q.lot).kind == .distillate &&
    (BusinessCreditsLaw.priceDrinks q.lot).isSome && q.entry.valid2025 && q.copyAtEntryAndAvailable)
  match q.proof with
  | .unrecorded => none
  | .entryCertificate b prior id amounts signed =>
    guard (prior && id && amounts && signed)
    effectiveCents b
  | .standard rate day sameProduct other authorization =>
    guard (rate ≤ 1350 && day.valid && day.stamp ≤ q.entry.stamp && sameProduct && (!other || authorization))
    return rate

structure CustomsRate where
  initialCents : Nat
  netCents : Nat
  refundBeforeInterestCents : Nat
  deriving Repr, DecidableEq

def customsRate (q : ImportRecord) : Option CustomsRate := do
  let rate ← approvedImportCents q
  let s := chargedDrink q.lot
  let total := unitQty s
  let eligible := craftUnits q.lot s
  let start := 5000*s.statutoryUnitsConsumedBefore
  let first := countIn start eligible (100000*5000)
  let both := countIn start eligible (22230000*5000)
  let initial := nearestUnit (total*rate) 5000
  let reduced := nearestUnit (first*(rate-1080)+(both-first)*(rate-16)+(total-both)*rate) 5000
  return ⟨initial,reduced,initial-reduced⟩

def importedCreditTerms (x : ImportRecord) : List (Norm Effect) :=
  let applicable := x.lot.foreign && (chargedDrink x.lot).kind == .distillate
  let bill := customsRate x
  let rate := approvedImportCents x
  [clause applicable False (.duty "Establish eligible imported content under 27 CFR 27.76 or use an approved standard rate under 27.77."),
   clause applicable False (.duty "Hold the certificate or approval at entry and make it available to TTB or CBP."),
   clause applicable rate.isSome (.missing "Entry certificate and prior eligibility documents, or an applicable TTB standard rate approval."),
   clause rate.isSome False (.units "effective cents per proof gallon" (rate.getD 0)),
   clause bill.isSome False (.units "section 5001 tax cents at import" ((bill.map (·.initialCents)).getD 0)),
   clause bill.isSome False (.units "assigned CBMA refund cents before interest" ((bill.map (·.refundBeforeInterestCents)).getD 0)),
   clause bill.isSome False (.units "net tax cents before interest" ((bill.map (·.netCents)).getD 0))]

def importRecord : ImportRecord :=
  ⟨borderSpirits,⟨2025,5,4⟩,true,.standard 1079 ⟨2025,4,1⟩ true false false⟩
def proofOfImport : Rule := rule importedCreditTerms importRecord

theorem wine_gallons_in_numerator :
    let amount := ImportedTaxBase.mk 22491 [⟨22650,1400⟩,⟨10200,1900⟩] 1009
    approvedImportCents {importRecord with proof := .entryCertificate amount true true true true} = some 1027 ∧
    approvedImportCents {importRecord with proof := .entryCertificate amount true true true false} = none ∧
    approvedImportCents importRecord = some 1079 ∧
    customsRate importRecord = some ⟨2158,1063,1095⟩ ∧
    customsRate {importRecord with copyAtEntryAndAvailable := false} = none ∧
    customsRate {importRecord with proof := .standard 1079 ⟨2025,5,1⟩ true true false} = none ∧
    customsRate {importRecord with proof := .standard 1079 ⟨2025,5,1⟩ true true true} =
      customsRate importRecord := by decide +kernel
end TaxLaw.ReviewCorporate
