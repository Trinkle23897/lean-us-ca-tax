import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalEnergyProofs

namespace TaxLaw.CheckFederalHomeEquipment
open Lean StatutoryCheck

open California (Date)
open CheckFederalEnergyCosts CheckFederalEnergyProofs
open HouseholdCreditsLaw (ImprovementCosts)

-- §48(a)(4)(C) was superseded. I5695 (2025), page 3 retains
-- the federal, state or local program and principal-purpose tests.
structure Funding where
  expenditureCents : Nat
  federalStateOrLocalProgram : Bool
  subsidizeEnergyProductionOrConservationPrincipalPurpose : Bool
  deriving Repr,ToJson,FromJson

def subsidy (x : Funding) :=
  if x.federalStateOrLocalProgram && x.subsidizeEnergyProductionOrConservationPrincipalPurpose
  then x.expenditureCents else 0

structure Asset where
  completedOrAuditPaid : Date
  firstUseIfReconstructed : Option Date
  placedInService : Date
  originalUseWithTaxpayer : Bool
  expectedLifeMonths : Nat
  serial : Option Display
  costsCents : ImprovementCosts
  financing : List Funding
  otherOccupantsOutlaysCents : Nat
  deriving Repr,ToJson,FromJson

structure Panel where
  asset : Asset
  conformsToNationalElectricalCode : Bool
  amperes : Nat
  enablesAssociatedWork : Bool
  useConsecutiveYearRule : Bool
  deriving Repr,ToJson,FromJson

-- The asset is either independent or the enabled property. Each
-- physical panel, branch circuit, feeder or improvement occurs once.
structure Entry where
  kind : Work
  asset : Asset
  panel : Option Panel
  deriving Repr,ToJson,FromJson

structure Sequence where
  priorFirst : Date
  tax : Period
  deriving Repr,ToJson,FromJson

def annual : Sequence := ⟨⟨2024,1,1⟩,calendar⟩

def paid (a : Asset) := a.firstUseIfReconstructed.getD a.completedOrAuditPaid
def prior (x : Sequence) (a : Asset) :=
  x.priorFirst.stamp ≤ (paid a).stamp && (paid a).stamp < x.tax.first.stamp

def inConjunction (x : Sequence) (a : Asset) (p : Panel) :=
  let first := x.tax.includes (paid a)
  let second := x.tax.includes (paid p.asset)
  (first && second) || (p.useConsecutiveYearRule &&
    ((first && prior x p.asset) || (second && prior x a)))

def coupledYear (x : Sequence) (a : Asset) (p : Panel) : Prop :=
  (x.tax.includes (paid a) ∨ (p.useConsecutiveYearRule ∧ prior x a)) ∧
  (x.tax.includes (paid p.asset) ∨ (p.useConsecutiveYearRule ∧ prior x p.asset)) ∧
  (x.tax.includes (paid a) ∨ x.tax.includes (paid p.asset))

theorem same_or_later_year (x : Sequence) (a : Asset) (p : Panel) :
    inConjunction x a p = true ↔ coupledYear x a p := by
  simp [inConjunction,coupledYear]
  grind

def adjusted (a : Asset) (k : Line) :=
  let c := a.costsCents
  { c with
    onsiteOriginal := if envelope k || k == Line.audit then 0 else c.onsiteOriginal
    connections := 0
    priceAdjustmentsAndExcludedSubsidies :=
      c.priceAdjustmentsAndExcludedSubsidies + (a.financing.map subsidy).sum }

def specified (k : Line) := k != .barrier && k != .audit

def documented (a : Asset) (k : Line) :=
  !specified k || a.placedInService.year ≤ 2024 || a.serial.any identity

def reliableAsset (a : Asset) (k : Line) :=
  (paid a).valid && a.placedInService.valid && a.completedOrAuditPaid.valid &&
    a.completedOrAuditPaid.stamp ≤ (paid a).stamp &&
    a.completedOrAuditPaid.stamp ≤ a.placedInService.stamp && valid (adjusted a k) &&
    (!specified k || a.placedInService.year ≤ 2024 ||
      a.serial.all (fun m => m.made.valid && m.made.stamp ≤ a.completedOrAuditPaid.stamp &&
        m.producer.application.valid &&
        m.producer.irsValidated.all (fun d => d.valid && m.producer.application.stamp ≤ d.stamp)))

def reliableEntry (e : Entry) :=
  reliableAsset e.asset (line e.kind) &&
    e.panel.all (fun f => reliableAsset f.asset .panel) &&
    match e.kind with
    | .biomass _ b => b ≤ 10000
    | .furnaceOrBoiler .oil _ r => r.diesel40A+r.secondGeneration40+r.transport45Z ≤ r.manufacturerRatedVolume
    | _ => true

def basic (h : Dwelling) (k : Line) (a : Asset) :=
  residential h && h.existing && a.placedInService.year ≤ 2025 &&
    (k == .audit || a.originalUseWithTaxpayer) && documented a k &&
    (!envelope k || (h.use == .principal121 && h.owned && 60 ≤ a.expectedLifeMonths)) &&
    (k != .audit || h.use == .principal121)

def homeConditions (h : Dwelling) (k : Line) (a : Asset) : Prop :=
  h.inUS ∧ h.use ≠ .notUsedAsResidence ∧ h.manufacturedHomeMeetsPart3280 ≠ some false ∧ h.existing ∧
  (k ≠ .audit → a.originalUseWithTaxpayer) ∧ (k = .audit → h.use = .principal121) ∧
  (envelope k → h.owned ∧ h.use = .principal121 ∧ 5 ≤ a.expectedLifeMonths/12) ∧
  a.placedInService.year < 2026 ∧
  (specified k ∧ a.placedInService.year > 2024 → ∃ m ∈ a.serial, identity m)

theorem home_exact (h : Dwelling) (k : Line) (a : Asset) :
    basic h k a = true ↔ homeConditions h k a := by
  cases m : a.serial <;> simp [homeConditions,basic,documented,residential,m] <;> grind

def wiring (h : Dwelling) (p : Panel) :=
  basic h .panel p.asset && p.conformsToNationalElectricalCode && 200 ≤ p.amperes && p.enablesAssociatedWork

def timedTogether (x : Sequence) (h : Dwelling) (e : Entry) (p : Panel) :=
  line e.kind != .audit && inConjunction x e.asset p && wiring h p

def paired (x : Sequence) (h : Dwelling) (e : Entry) (p : Panel) : Prop :=
  line e.kind ≠ .audit ∧ coupledYear x e.asset p ∧
  homeConditions h .panel p.asset ∧ p.enablesAssociatedWork ∧
    p.conformsToNationalElectricalCode ∧ p.amperes ≥ 200

theorem panel_exact (x : Sequence) (h : Dwelling) (e : Entry) (p : Panel) :
    timedTogether x h e p = true ↔ paired x h e p := by
  simp [timedTogether,paired,wiring,same_or_later_year,home_exact]
  grind

structure Charge where
  kind : Line
  personal : Rat
  otherResidents : Rat
  deriving DecidableEq

def charge (a : Asset) (k : Line) : Charge :=
  ⟨k,expense (adjusted a k),cents a.otherOccupantsOutlaysCents⟩

def lawfulCost (a : Asset) (k : Line) : Charge :=
  ⟨k,outlay (adjusted a k),cents a.otherOccupantsOutlaysCents⟩

theorem charge_exact (a : Asset) (k : Line) : charge a k = lawfulCost a k := by
  simp [charge,lawfulCost,expenses_exact]

def qualify (x : Sequence) (h : Dwelling) (e : Entry) : List Charge :=
  let k := line e.kind
  if !basic h k e.asset || !performance e.kind then [] else
    let c := charge e.asset k
    match e.panel with
    | some p =>
      if timedTogether x h e p then
        if envelope k || c.personal > 0 then [c,charge p.asset .panel] else [c]
      else if x.tax.includes (paid e.asset) then [c] else []
    | none => if x.tax.includes (paid e.asset) then [c] else []

noncomputable def purchases (x : Sequence) (h : Dwelling) (e : Entry) : List Charge := by
  classical
  let kind := line e.kind
  let c := lawfulCost e.asset kind
  let both := ∃ p ∈ e.panel, paired x h e p
  exact if certified e.kind ∧ homeConditions h kind e.asset ∧
    (x.tax.includes (paid e.asset) ∨ both) then
      c :: (match e.panel with
        | none => []
        | some p => if paired x h e p ∧ (0 < c.personal ∨ envelope kind) then
            [lawfulCost p.asset .panel] else [])
    else []

theorem eligibility_exact (x : Sequence) (h : Dwelling) (e : Entry) :
    qualify x h e = purchases x h e := by
  cases o : e.panel <;>
    simp [qualify,purchases,o,←performance_exact,←panel_exact,←home_exact,←charge_exact] <;> grind

end TaxLaw.CheckFederalHomeEquipment
