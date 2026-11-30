import TaxLaw.InvestmentFinancing
import TaxLaw.BusinessCreditOrder

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)
open BarrierLaw (BasisFor)

def codeForBasis : BasisFor → Option CreditSection
  | .rehab => some .c47
  | .energy => some .c48
  | .advancedCoal => some .c48A
  | .gasification => some .c48B
  | .energyProject => some .c48C
  | .manufacturing => some .c48D
  | .cleanFacility | .storage => some .c48E
  | .other => none

def investmentSection (c : CreditSection) :=
  [CreditSection.c47,.c48,.c48A,.c48B,.c48C,.c48D,.c48E].contains c

structure GeographicExpansion where
  significantForeignCountryOfConcernTransaction : Bool
  materialManufacturingExpansion : Bool
  primarilyLegacyChips : Bool
  allowed48dPriorYear : Bool
  daysFromTreasuryNoticeToAcceptedCessation : Option Nat
  deriving Repr, ToJson, FromJson

def applicableDeal (q : GeographicExpansion) :=
  q.significantForeignCountryOfConcernTransaction && q.materialManufacturingExpansion &&
    !q.primarilyLegacyChips
def curedDeal (q : GeographicExpansion) :=
  q.daysFromTreasuryNoticeToAcceptedCessation.any (· ≤ 45)

inductive AssetEvent where
  | continued
  | disposition (reason : Incentives.EndUse)
  | section1041
  /-- Prior amounts supplied for the unprotected portion only. -/
  | progressCessation (reason : Incentives.EndUse) (leasePassesThroughEntireAmount : Bool)
  | excessProgressOnService
  | expansion (e : GeographicExpansion)
  | payment7701a51D
  deriving Repr, ToJson, FromJson

def anniversaryCount (placed on : Date) :=
  on.year - placed.year - (if (placed.month*100+placed.day) > (on.month*100+on.day) then 1 else 0)

structure RecaptureProperty where
  kind : BasisFor
  placed : Date
  changed : Date
  event : AssetEvent
  /-- All and only prior years and other credit carry balances affected
      by removing this property or progress amount, including results
      after rerunning applicable §38 limits and §39 allocations. -/
  prior : List PriorAllowance
  affectedCarry : List CreditLot
  affectedPassive : Nat
  counterfactualAndBalancesVerified : Bool
  deriving Repr, ToJson, FromJson

def disposedShare (x : RecaptureProperty) : Nat :=
  match x.event with
  | .continued | .section1041 | .payment7701a51D => 0
  | .disposition e =>
    if Incentives.preserved e then 0 else Incentives.rateRemaining (anniversaryCount x.placed x.changed)
  | .progressCessation e covered =>
    if Incentives.preserved e || covered then 0 else 5
  | .excessProgressOnService => 5
  | .expansion q =>
    if x.kind == .manufacturing && q.allowed48dPriorYear && applicableDeal q &&
       !curedDeal q && creditPeriodContains x.placed 10 x.changed then 5 else 0

theorem disposal_rate_bounded (x : RecaptureProperty) : disposedShare x ≤ 5 := by
  unfold disposedShare
  cases x.event <;> simp [Incentives.rateRemaining] <;> split <;> omega

def disposalKnown (x : RecaptureProperty) :=
  let properDate := match x.event with
    | .progressCessation .. => true
    | .excessProgressOnService => x.placed.year == 2025
    | _ => x.placed.stamp ≤ x.changed.stamp
  let code := codeForBasis x.kind
  code.isSome && x.changed.valid2025 && properDate && x.placed.valid &&
    !(x.placed.month == 2 && x.placed.day == 29) && x.counterfactualAndBalancesVerified &&
    priorAllowancesKnown x.prior &&
    x.affectedCarry.all (fun c => c.origin < 2025 && validBusinessLot c && some c.component == code)

/-- Already verified amounts in whole dollars. Reduce each balance
    exactly once. Refiling a subsequent sale requires the adjusted lot. -/
def adjustedLot (fifths : Nat) (c : CreditLot) :=
  {c with dollars := c.dollars - DRD.ratio fifths 5 c.dollars}

structure RecaptureNotice where
  percent : Nat
  additionalTax : Nat
  carryReduction : Nat
  retainedCarry : List CreditLot
  passiveReduction : Nat
  basisRestoredBeforeEvent : Nat
  deriving Repr, DecidableEq, ToJson

def investmentRecapture (x : RecaptureProperty) : Option RecaptureNotice := do
  guard (disposalKnown x)
  let fifths := disposedShare x
  let revised := x.affectedCarry.map (adjustedLot fifths)
  let carry := lotTotal x.affectedCarry - lotTotal revised
  let passive := DRD.ratio fifths 5 x.affectedPassive
  let tax := DRD.ratio fifths 5 (netAllowanceChange x.prior)
  let restored := Incentives.basisPart (energyHalf x.kind) (tax+carry+passive)
  return ⟨fifths*20,tax,carry,revised,passive,restored⟩

theorem retained_carry_preserves_origins (c : CreditLot) (n : Nat) :
    (adjustedLot n c).origin = c.origin ∧ (adjustedLot n c).dollars ≤ c.dollars := by
  exact ⟨rfl,Nat.sub_le _ _⟩

structure UtilityChoice where
  eligibleStorage48c6 : Bool
  maximumCapacityKWh : Nat
  legallyProhibited : Bool
  separateTimelyElection : Bool
  consentedRevocation : Bool
  deriving Repr, ToJson, FromJson

def disregardRegulatedLimit (u : UtilityChoice) :=
  u.eligibleStorage48c6 && u.maximumCapacityKWh > 500 && !u.legallyProhibited &&
  u.separateTimelyElection && !u.consentedRevocation

def earlyDisposition (day : Nat) : RecaptureProperty :=
  let carry : CreditLot := {component := .c48,origin := 2023,dollars := 4000,firstCarryYear := 2022}
  ⟨.energy,⟨2023,6,2⟩,⟨2025,6,day⟩,.disposition .other,
   [⟨2023,12000,2000⟩,⟨2024,8000,3000⟩],[carry],1000,true⟩

theorem anniversary_changes_tax_carry_and_basis :
    let summary := fun (q : RecaptureProperty) => (investmentRecapture q).map
      (fun v => (v.additionalTax,v.carryReduction,v.passiveReduction,v.basisRestoredBeforeEvent))
    summary (earlyDisposition 1) = some (12000,3200,800,8000) ∧
    summary (earlyDisposition 2) = some (9000,2400,600,6000) ∧
    summary {earlyDisposition 2 with event := .section1041} = some (0,0,0,0) := by decide +kernel

theorem accepted_cure45 :
    let e := fun (n : Nat) => AssetEvent.expansion ⟨true,true,false,true,some n⟩
    let q := {earlyDisposition 1 with kind := .manufacturing,affectedCarry := []}
    disposedShare {q with event := e 45} = 0 ∧
    disposedShare {q with event := e 46} = 5 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
