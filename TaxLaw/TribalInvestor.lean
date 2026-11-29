import TaxLaw.TribalInterest
namespace TaxLaw.Tribal
open Lean
structure Holding where
  bond : Financing
  -- True only with an independent exemption or immunity ruling for
  -- the interest. False requires verification that it is taxable.
  stateExemptionEstablished : Option Bool
  buyerWages : Nat
  noStripsRefundingCarryEffectsFeesOrOtherRelief : Bool
  deriving Repr,ToJson,FromJson

def untreated (b : Alt.Bond) := b.refunded.isNone && b.original.isNone && !b.strips

def evaluated (x : Holding) :=
  let b := x.bond.obligation
  x.buyerWages ≥ 60000 && b.uses.proceeds > 0 &&
    x.noStripsRefundingCarryEffectsFeesOrOtherRelief && untreated b &&
    b.minimumOnlyDeduction == 0 && b.current.valid && 2010 < b.current.year && b.current.year ≤ 2025 &&
    x.bond.identityUseAndRemainingBondFactsReviewed &&
    (!b.caOrLocalCA || x.stateExemptionEstablished == some true)

structure Record where
  classification : Route
  originalPrivate141 : Bool
  deemedPrivate : Bool
  qualifiedSmall : Bool
  volumeCapWaived : Bool
  instrumentalityStateFor141 : Bool
  lastTestingDay90 : Option Date
  priorYearFindings : List EndResult
  interest : Nat
  usTaxable : Nat
  exemptUS : Nat
  californiaTaxable : Nat
  minimumPreference : Nat
  deriving Repr,ToJson,DecidableEq

def classified (x : Financing) (us ca : Bool) : Record :=
  let b := x.obligation
  ⟨route x,Alt.isPrivate b.uses,treatedPrivate x,treatedSmall x,section146Inapplicable x,
    route x == .development,x.priorTests.getLast?.map (fun y => deadline y.year),
    x.priorTests.map (employment (original b)),b.interest,if us then 0 else b.interest,
    if us then b.interest else 0,if ca then 0 else b.interest,pref x us⟩

def owner (wages : Nat) (r : Record) : Personal.Input :=
  let blank := Loss.simpleReturn {Loss.zero with wagesOneEarner := wages} 0 0 0 0
  let h := {blank.base.household with taxableInterest := r.usTaxable, taxExemptInterest := r.exemptUS}
  let ca := {blank.base.california with
    adjustments := {otherStateMunicipalInterest := r.californiaTaxable-r.usTaxable,
                    otherSubtractions := r.usTaxable-r.californiaTaxable}}
  {blank with base := {blank.base with household := h, california := ca},otherFederalAMTI := r.minimumPreference}

structure Yield where
  bond : Record
  owner : Personal.Output
  deriving Repr,ToJson

def file (x : Holding) : Except String Yield :=
  if !evaluated x then .error "Review scope, federal qualification, state ruling and adjustments" else
  match right103 x.bond 2025,x.stateExemptionEstablished with
  | some us,some ca =>
    let r := classified x.bond us ca
    (Personal.calculate (owner x.buyerWages r)).map (fun p => ⟨r,p⟩)
  | _,_ => .error "Resolve issuing authority, employment tests, exceptions and state treatment independently"

theorem independent_state (b : Financing) (us ca : Bool) :
    let r := classified b us ca
    r.usTaxable+r.exemptUS = r.interest ∧ r.minimumPreference ≤ r.exemptUS ∧
    r.californiaTaxable = (classified b (!us) ca).californiaTaxable := by
  have h := preference_limited b us
  cases us <;> simp_all [classified]

theorem income_bridge (r : Record) (w : Nat) :
    let input := owner w r
    input.base.household.taxableInterest +
      input.base.california.adjustments.otherStateMunicipalInterest -
      input.base.california.adjustments.otherSubtractions = r.californiaTaxable ∧
      input.otherFederalAMTI = r.minimumPreference :=
  ⟨Issue.reconciles ..,rfl⟩

theorem accountable (x : Holding) (r : Yield) (ok : file x = .ok r) :
    Personal.calculate (owner x.buyerWages r.bond) = .ok r.owner ∧
      ∃ us ca, right103 x.bond 2025 = some us ∧ x.stateExemptionEstablished = some ca ∧
        r.bond = classified x.bond us ca := by
  unfold file at ok; split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i us ca e f
  cases h : Personal.calculate (owner x.buyerWages (classified x.bond us ca)) with
  | error _ => simp [h,Except.map] at ok
  | ok _ =>
    simp [h,Except.map] at ok
    subst r
    exact ⟨h,us,ca,e,f,rfl⟩
end TaxLaw.Tribal
