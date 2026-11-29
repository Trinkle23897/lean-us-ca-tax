import TaxLaw.CorporatePeriods
namespace TaxLaw.CorpContact
open Lean
open California Enterprise Franchise

-- §23101(d) takes each member's actual share. Allow simple identical
-- percentage allocations here. Reject fractional dollars instead of
-- rounding near the strict threshold. Special allocations may be
-- supplied as already determined shares using 1/1.
structure Share where
  partnershipKey : Nat
  numerator : Nat
  denominator : Nat
  sales : Factor
  property : Factor
  compensation : Factor
  deriving Repr, ToJson, FromJson

def exactAmount (s : Share) (t : Factor) :=
  t.here ≤ t.total && s.numerator*t.here % s.denominator == 0 &&
    s.numerator*t.total % s.denominator == 0

def supported (s : Share) :=
  0 < s.numerator && s.numerator ≤ s.denominator &&
  exactAmount s s.sales && exactAmount s s.property && exactAmount s s.compensation

def allocated (s : Share) (t : Factor) : Factor :=
  ⟨s.numerator*t.here/s.denominator,s.numerator*t.total/s.denominator⟩

theorem exactly_pro_rata (s : Share) (t : Factor) (h : exactAmount s t) :
    let r := allocated s t
    r.here ≤ r.total ∧ r.here*s.denominator = s.numerator*t.here ∧
    r.total*s.denominator = s.numerator*t.total := by
  simp [exactAmount,and_assoc] at h
  obtain ⟨ok,a,b⟩ := h
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_left _ ok),
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero a), Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero b)⟩

def shares (xs : List Share) : Additional :=
  ⟨xs.map fun s => allocated s s.sales,
   xs.map fun s => allocated s s.property,
   xs.map fun s => allocated s s.compensation⟩

inductive Outside where
  | general
  | passiveStocksOrBonds (holdsOrOrganized trading distributionsOnly : Bool)
  | exhibit (test : Exhibition)
  deriving Repr, ToJson, FromJson

def exclusion (inc : Bool) : Outside → Bool
  | .general => false
  | .passiveStocksOrBonds h t d => h && !t && d
  | .exhibit x => showEligible inc x

theorem inactive_portfolio (i h t d : Bool) :
    exclusion i (.passiveStocksOrBonds h t d) ↔ h ∧ ¬t ∧ d := by
  simp [exclusion,and_assoc]

theorem sole_convention (i : Bool) (t : Exhibition) :
    exclusion i (.exhibit t) ↔ ¬i ∧ t.soleActivity513d3A ∧
      t.taxableYearDaysOrParts ≤ 7 ∧ t.reportableGroupGrossCents ≤ 1000000 := by
  simp [exclusion,showEligible,and_assoc]

-- A general partner's activities, agent/contractor sales, sourcing and
-- the ownership schedule must be verified. Aggregation for doing
-- business must never silently change Schedule R.
structure Contact where
  sharesNotCounted : List Share
  outside : Outside
  activityAttributionOwnFactorsSharesAndExclusionsReviewed : Bool
  deriving Repr, ToJson, FromJson

def shareList (q : Contact) := q.sharesNotCounted.map (·.partnershipKey)

def ready (q : Contact) : Bool :=
  q.activityAttributionOwnFactorsSharesAndExclusionsReviewed &&
    decide (shareList q).Nodup && q.sharesNotCounted.all supported

def verdict (a : Corp.Activities) (q : Contact) : Option Bool :=
  if ready q then
    (Franchise.nexus a (shares q.sharesNotCounted)).map (· && !exclusion a.incorporatedHere q.outside)
  else none

theorem no_duplicated_share (a : Corp.Activities) (q : Contact) (does : Bool)
    (done : verdict a q = some does) :
    (shareList q).Nodup ∧ ∀ s ∈ q.sharesNotCounted, supported s := by
  have ok : ready q := by unfold verdict at done; grind
  simp [ready,and_assoc] at ok
  exact ok.2

theorem present_despite_exception (a : Corp.Activities) (q : Contact)
    (reg : a.qualifiedHere) (ex : exclusion a.incorporatedHere q.outside)
    (d : Bool) (v : verdict a q = some d) : d = false ∧ present a d := by
  simp [verdict,ex] at v
  simp [present,reg]; grind

theorem corporate_nexus (a : Corp.Activities) (q : Contact) :
    let p := shares q.sharesNotCounted
    verdict a q = some true ↔ ready q ∧
      (∀ t ∈ ordered a p, t.here ≤ t.total) ∧ grounds (full a p) ∧
      ¬exclusion a.incorporatedHere q.outside := by
  unfold verdict
  by_cases h : ready q
  · simp [h,distributive,and_assoc]
  · simp [h]
end TaxLaw.CorpContact
