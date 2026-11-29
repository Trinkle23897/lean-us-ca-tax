import TaxLaw.CouponListed
namespace TaxLaw.Coupon
open Lean
open California (Date)
open SourceReading

inductive Case where
  | lotValues (p : Position) (stripper : Option Disposing)
  | period (q : Note) (taxExempt1275a3 : Bool) (fromDay before : Date)
  | delegation (kind : Request) (inEffect : Option Bool)
  | classification (debt separationBeforePayable paper acquisition referenceBasis : Bool)
  deriving Repr,FromJson,ToJson

inductive Result where
  | split (basis : Assigned)
  | period (originalIssue : Date) (life : Portions) (current : Window)
  | ruling (action : Extension)
  | definition (separated newPurchase : Bool)
  | review
  deriving Repr,ToJson,DecidableEq

def determine : Case → Result
  | .lotValues p how =>
    match splitBundle p how with
    | none => .review
    | some a => .split a
  | .period q u a b =>
    if !consistent q || !schedule q u || a.stamp < q.bought.stamp || b.stamp > q.due.stamp
    then .review else
    match duration q u a b with
    | none => .review
    | some w => .period q.bought (divide q u) w
  | .delegation k legal => .ruling (extend k legal)
  | .classification debt sep paper got carry =>
    .definition (detached debt sep paper) (purchase got carry)

theorem accrued_period (q : Note) (u : Bool) (a b first : Date) (p : Portions) (w : Window)
    (ok : determine (.period q u a b) = .period first p w) :
    first = q.bought ∧ p.exemptOID+p.taxableOID+p.otherDiscount = total q ∧
      w.closingBasis = w.startingBasis + w.allocation.exemptCents + w.allocation.taxableCents := by
  simp only [determine] at ok
  split at ok <;> try contradiction
  rename_i h
  split at ok <;> try contradiction
  rename_i r hx
  obtain ⟨rfl,rfl,rfl⟩ := Result.period.inj ok
  have v : consistent q := by
    cases c : consistent q <;> simp_all
  exact ⟨rfl,(no_lost_discount q u v).1,(interval _ _ _ _ _ hx).1⟩

def terms : Article "US:1286" := ⟨direct (fun _ => true) determine⟩

structure StateQuestion where
  issuer : Issuer
  everStrippedAfterOriginal : Bool
  privatePayment : Bool
  privateSecurity : Bool
  publicImprovements : Bool
  interestCents : Nat
  reading : Interpretation
  strip : Option Note
  deriving Repr,FromJson,ToJson

structure StateReply where
  treatment : CaliforniaResult
  plainExemptCents : Option Nat
  splitDiscount : Option Portions
  deriving Repr,ToJson,DecidableEq

def answer (s : StateQuestion) : StateReply :=
  let law := caRule s.issuer s.everStrippedAfterOriginal s.privatePayment
                  s.privateSecurity s.publicImprovements s.reading
  let plain := if law == .exemptInterest && s.strip.isNone then some s.interestCents else none
  let discounted := if law == .formerD && s.interestCents == 0 then
    s.strip.bind fun q => if consistent q && !older q && !tiny q then some (divide q true) else none
    else none
  ⟨law,plain,discounted⟩

def stateInterest : Article "CA:17133" := ⟨direct (fun _ => true) answer⟩

theorem no_automatic_exemption (s : StateQuestion) (h : s.everStrippedAfterOriginal) :
    (answer s).plainExemptCents = none ∧
      (s.reading = .unresolved → (answer s).splitDiscount = none) := by
  unfold answer caRule
  cases t : s.reading <;> by_cases m : place s.issuer = some .california <;>
    simp [h,m,target,from1286_d]
end TaxLaw.Coupon
