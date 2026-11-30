import TaxLaw.ResourcePropertyElections

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
namespace ExtractionInput
deriving instance Repr, ToJson, FromJson for Extraction.Production, Extraction.Seabed
end ExtractionInput

structure RetainedPayment where
  kind : Extraction.Production
  amount : Nat
  individualInterest614a : Bool
  deriving Repr, ToJson, FromJson
def mortgageAmount (x : RetainedPayment) :=
  match Extraction.produced x.amount x.kind with
  | .loanNoInterestInMinerals n => n
  | .purchaseMortgage => x.amount
  | _ => 0
def retainedPaymentRows (x : RetainedPayment) : List Finding :=
  let ok := x.individualInterest614a
  let n := mortgageAmount x
  let carved := ok && (x.kind matches .carved ..)
  let lessee := ok && (x.kind matches .lessor true)
  [amountIf carved n ++ instructionIf (carved && n > 0) "Mortgage principal confers no mineral interest." ++
    amountIf (carved && n < x.amount) (x.amount-n),
   amountIf (ok && (x.kind matches .seller)) n ++
    instructionIf (ok && (x.kind matches .seller)) "Purchase money mortgage, outside economic mineral interests.",
   amountIf lessee x.amount ++ instructionIf lessee "Installment lease bonus to the lessor." ++
    instructionIf (ok && (x.kind matches .lessor false)) "Determine the lessor's own treatment independently.",
   instructionIf ok "Separate interest, deposit and parcel under §614(a).",
   reviewIf (!ok) "Confirm §614(a) property and production payment under implementing regulations."]
structure NationalShelf where
  rights : Extraction.Seabed
  usPossession : Bool := false
  personalServices : Nat
  deriving Repr, ToJson, FromJson
def coveredShelf (x : NationalShelf) :=
  let r := x.rights
  r.concernsExplorationOrExploitation && r.adjacentToCountryWaters && r.exclusiveRightsByInternationalLaw &&
    (!r.foreign || (r.exercisesTaxJurisdiction && !x.usPossession))
def shelfBoundaryRows (x : NationalShelf) : List Finding :=
  let ok := coveredShelf x
  let abroad := x.rights.foreign
  [amountIf ok x.personalServices,
   instructionIf (ok && !abroad && !x.usPossession) "Include seabed and subsoil in U.S. geography for these resources and services.",
   instructionIf (ok && abroad) "Taxing foreign country includes its adjacent shelf." ++
     instructionIf (ok && x.usPossession) "Possession includes its adjacent shelf." ++
     reviewIf (abroad && x.usPossession) "Choose a possession or a foreign country.",
   instructionIf (ok && abroad) "Adjacency under §638 does not create a contiguous country."]
theorem uncovered_and_development_portions :
    coveredShelf ⟨⟨true,true,true,true,false⟩,false,60000⟩ = false ∧
    coveredShelf ⟨⟨true,true,true,false,false⟩,true,60000⟩ = true ∧
    mortgageAmount ⟨.carved true 17500,20000,true⟩ = 17500 ∧
    mortgageAmount ⟨.carved false 17500,20000,true⟩ = 20000 := by decide +kernel

inductive RawProduct where
  | timber | decorativeEvergreen (growthStart : Date) | coal | iron (domestic : Bool)
  deriving Repr, ToJson, FromJson
structure ResourceSale where
  product : RawProduct
  activity : Extraction.Timber
  acquired : Date
  severedOrSold : Date
  electedEarlierPayment : Option Date := none
  qualifyingOwnerOrCutContract : Bool := true
  retainsEconomicInterest : Bool := false
  effectiveCutElectionCoveringAllTimber : Bool := false
  cutsForSaleOrBusiness : Bool := false
  miningParticipant : Bool := false
  barred267or707 : Bool := false
  commonControl : Bool := false
  computingSubchapterG : Bool := false
  capitalRateLower : Bool
  openingTimberValue : Nat
  adjustedDepletionBasis : Nat
  disallowed272 : Nat := 0
  realized : Option Nat
  priorPool : Extraction.Pool
  datesBasisElectionsAndOwnershipVerified : Bool
  deriving Repr, ToJson, FromJson
def disposition631 (x : ResourceSale) := x.electedEarlierPayment.getD x.severedOrSold
def olderThan (first last : Date) (years : Nat) :=
  let limit := ISO.afterMonths first (12*years)
  first.valid && limit.valid && limit.stamp < last.stamp
def timberOrTree (s : ResourceSale) :=
  match s.product with
  | .timber => true
  | .decorativeEvergreen d => olderThan d s.severedOrSold 6
  | _ => false
def resourceUse (s : ResourceSale) : Extraction.LandUse :=
  let mine := s.product matches .coal | .iron true
  ⟨s.activity,olderThan s.acquired (disposition631 s) 1, timberOrTree s,
    s.effectiveCutElectionCoveringAllTimber && s.cutsForSaleOrBusiness,
    s.realized.isSome, mine && s.retainsEconomicInterest,
    s.miningParticipant,s.barred267or707 || s.commonControl,s.computingSubchapterG,
    s.capitalRateLower,s.openingTimberValue,s.adjustedDepletionBasis,s.disallowed272,s.realized⟩
def sale631 (x : ResourceSale) : Option Extraction.Combined := do
  guard (x.datesBasisElectionsAndOwnershipVerified && x.qualifyingOwnerOrCutContract &&
    x.severedOrSold.valid && (disposition631 x).valid2025 &&
    x.electedEarlierPayment.all (fun d => x.activity == .transfer && x.retainsEconomicInterest &&
      d.stamp < x.severedOrSold.stamp))
  (Extraction.harvest ⟨resourceUse x,x.priorPool,true⟩).toOption
def salesOfResources (x : ResourceSale) : List Finding :=
  let r := sale631 x
  let rock := x.activity == .coalOrIron
  let gains := fun (act : Extraction.Timber) =>
    let ok := r.isSome && x.activity == act
    dateIf ok (disposition631 x) ++
    balanceIf ok ((r.map (·.sale.qualifying)).getD 0) ++
    balanceIf ok ((r.map (·.allOrdinary)).getD 0) ++
    amountIf ok ((r.map (·.classification.longTerm)).getD 0)
  [gains .cut ++ optionalAmount (r.bind (·.sale.costAfterCut)) ++
     instructionIf (x.effectiveCutElectionCoveringAllTimber && x.activity == .cut) "Binding for all timber. Check consent rules for revocation and renewed election." ++
     reviewIf r.isNone "Verify holding period, eligibility, election, disposal date, realization and §1231 losses.",
   gains .transfer ++ instructionIf (x.activity == .transfer) "Determine lessee rent and royalty deductions separately.",
   gains .coalOrIron ++ instructionIf (r.any (·.sale.deniesPercentage)) "Deny percentage depletion." ++
     instructionIf rock "Use mining date. Determine lessee rent and royalty deductions independently.",
   instructionIf (rock && x.barred267or707) "Related-person mining exclusion.",
   instructionIf (rock && x.commonControl) "Common-control mining exclusion."]
def harvestEvergreen (day : Nat) : ResourceSale :=
  {product := .decorativeEvergreen ⟨2019,12,15⟩,activity := .cut,acquired := ⟨2024,8,1⟩,
   severedOrSold := ⟨2025,12,day⟩,effectiveCutElectionCoveringAllTimber := true,cutsForSaleOrBusiness := true,
   capitalRateLower := true,openingTimberValue := 32000,adjustedDepletionBasis := 11000,realized := some 35500,
   priorPool := ⟨0,0,0,[3000,0,0,0,0]⟩,datesBasisElectionsAndOwnershipVerified := true}
theorem beyond_six_years_and_lookback :
    sale631 (harvestEvergreen 15) = none ∧
    (sale631 (harvestEvergreen 16)).map (fun r => (r.allOrdinary,r.classification.longTerm)) =
      some (6500,18000) := by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
