import TaxLaw.CouponPeriod
import TaxLaw.BondReturn
namespace TaxLaw.Coupon
open Lean
open California (Date)
structure Investor where
  note : Note
  issuer : Issuer
  source : Alt.Bond
  stateReading : Interpretation
  -- Outside CA, other federal/state immunity must be ruled out.
  otherStateObligationVerifiedTaxableHere : Bool
  -- Long-term strip, not inventory, acquired in a purchase,
  -- no later changes of owner, no exceptions under §§1272/1288.
  purchaseCrossReferenceAndNoFurtherAdjustmentsEstablished : Bool
  soleWages : Nat
  deriving Repr,ToJson,FromJson

def state (x : Investor) : Option Bool :=
  match caRule x.issuer true false false false x.stateReading with
  | .formerD => some true
  | .otherBasisRequired =>
    if place x.issuer == some .otherState && x.otherStateObligationVerifiedTaxableHere
    then some false else none
  | _ => none

theorem unresolved_state (x : Investor) (ca : place x.issuer = some .california) :
    (state x = some true ↔ x.stateReading = .formerTextConfirmed) ∧
    (x.stateReading ≠ .formerTextConfirmed → state x = none) := by
  unfold state caRule
  cases t : x.stateReading <;> simp [ca,target,from1286_d]

def ready (x : Investor) :=
  let q := x.note
  let b := x.source
  x.purchaseCrossReferenceAndNoFurtherAdjustmentsEstablished && x.soleWages ≥ 60000 &&
    b.current.valid && b.current.stamp ≥ 19910808 && b.current.stamp ≤ q.bought.stamp &&
    b.stateLocalDebt && b.strips && b.caOrLocalCA == (place x.issuer == some .california) &&
    b.interest == 0 && b.uses.proceeds > 0 && b.refunded.isNone && b.original.isNone &&
    !Alt.isPrivate b.uses && q.monthsPerPeriod*q.periods > 12 &&
    q.bought.year ≤ 2025 && 2025 < q.due.year &&
    !older q && !tiny q && consistent q

def dollars (cents : Nat) := (cents+50)/100

def taxpayer (wages : Nat) (u c : Window) : Personal.Input :=
  let us := dollars u.allocation.taxableCents
  let ca := dollars c.allocation.taxableCents
  let blank := Loss.simpleReturn {Loss.zero with wagesOneEarner := wages} 0 0 0 0
  let h := {blank.base.household with taxableInterest := us,
                                      taxExemptInterest := dollars u.allocation.exemptCents}
  let localData := {blank.base.california with
    adjustments := {otherStateMunicipalInterest := ca-us, otherSubtractions := us-ca}}
  {blank with base := {blank.base with household := h, california := localData}}

theorem state_adjustment (w : Nat) (u c : Window) :
    let q := taxpayer w u c
    q.base.household.taxableInterest + q.base.california.adjustments.otherStateMunicipalInterest -
      q.base.california.adjustments.otherSubtractions = dollars c.allocation.taxableCents ∧
      q.base.household.taxExemptInterest = dollars u.allocation.exemptCents :=
  ⟨Issue.reconciles ..,rfl⟩

structure Tax where
  federalStrip : Window
  stateStrip : Window
  person : Personal.Output
  deriving Repr, ToJson

def calendar (q : Note) (u : Bool) :=
  if schedule q u then duration q u ⟨2025,1,1⟩ ⟨2026,1,1⟩ else none

def file (x : Investor) : Except String Tax :=
  if !ready x then .error "Resolve issuer, scope, acquisition, yield, periods and downstream tax effects" else
  match (municipal x.issuer x.source).bind (calendar x.note),
        (state x).bind (calendar x.note) with
  | some u,some c => (Personal.calculate (taxpayer x.soleWages u c)).map (fun p => ⟨u,c,p⟩)
  | _,_ => .error "Resolve both OID schedules and applicable state treatment including the reference in CA 17133"

theorem passes_both (x : Investor) (t : Tax) (ok : file x = .ok t) :
    ready x ∧ Personal.calculate (taxpayer x.soleWages t.federalStrip t.stateStrip) = .ok t.person ∧
      ∃ us ca, municipal x.issuer x.source = some us ∧ state x = some ca ∧
        calendar x.note us = some t.federalStrip ∧ calendar x.note ca = some t.stateStrip := by
  unfold file at ok
  split at ok <;> try contradiction
  rename_i h
  split at ok <;> try contradiction
  rename_i u c e d
  obtain ⟨us,a,f⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨ca,b,g⟩ := Option.bind_eq_some_iff.mp d
  cases z : Personal.calculate (taxpayer x.soleWages u c) with
  | error _ => simp [z,Except.map] at ok
  | ok p =>
    simp only [z,Except.map,Except.ok.injEq] at ok
    subst t
    exact ⟨by simpa using h,z,us,ca,a,b,f,g⟩
end TaxLaw.Coupon
