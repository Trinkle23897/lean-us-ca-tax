import TaxLaw.DealerAdvance
import TaxLaw.Households
import TaxLaw.InterestOnTax
namespace TaxLaw.Remedy
open SourceReading Procedure Merchants Lean
def laterDate (a b : Date) := if b.stamp > a.stamp then b else a
def back (d : Date) (n : Nat) :=
  let y := (n+11)/12
  months {d with year := d.year-y} (12*y-n)
inductive Kind where
  | wageWithholding | estimated | foreignWithheld | ordinary
  deriving Repr,DecidableEq,ToJson,FromJson
structure Deposit where
  kind : Kind
  actual : Date
  dollars : Nat
  deriving Repr,ToJson,FromJson
structure Claims where
  unextendedDue : Date
  returnFiled : Option Date
  claimOrAgencyAllowance : Date
  ordinaryExtensionMonths : Nat
  deposits : List Deposit
  taxDue : Nat
  designatedNextYear : Nat
  deriving Repr,ToJson,FromJson
-- §6513(a) treats early actual payments differently for §6511(a) and (b)(2).
-- Calendar-year wage withholding and estimated tax have special deemed dates under both.
def paidOn (lookback : Bool) (q : Claims) (r : Deposit) : Date :=
  match r.kind with
  | .ordinary => if lookback then laterDate q.unextendedDue r.actual else r.actual
  | .wageWithholding => ⟨q.unextendedDue.year,4,15⟩
  | .estimated | .foreignWithheld => q.unextendedDue
def threeEnd (q : Claims) :=
  q.returnFiled.map (fun d => months (laterDate q.unextendedDue d) 36)
def withinThree (q : Claims) :=
  q.returnFiled.any (fun d => d.stamp ≤ q.claimOrAgencyAllowance.stamp) &&
    (threeEnd q).any (fun d => q.claimOrAgencyAllowance.stamp ≤ d.stamp)
def withinTwo (q : Claims) :=
  q.deposits.any (fun r => r.dollars > 0 && (paidOn false q r).stamp ≤ q.claimOrAgencyAllowance.stamp &&
    q.claimOrAgencyAllowance.stamp ≤ (months (paidOn false q r) 24).stamp)
def leftOver (q : Claims) := (q.deposits.map Deposit.dollars).sum-q.taxDue-q.designatedNextYear
structure Window where
  withinReturnPeriod : Bool
  timely : Bool
  startOfLookback : Date
  paidWithin : Nat
  overpaidAfterNextYear : Nat
  maximumBeforeOffsets : Nat
  deriving Repr,DecidableEq,ToJson
def limited (three : Bool) (q : Claims) : Window :=
  let day := q.claimOrAgencyAllowance
  let earliest := back day (if three then 36+q.ordinaryExtensionMonths else 24)
  let paid := ((q.deposits.filter (fun p => earliest.stamp ≤ (paidOn true q p).stamp &&
                       (paidOn true q p).stamp ≤ day.stamp)).map Deposit.dollars).sum
  let timely := three || withinTwo q
  ⟨three,timely,earliest,paid,leftOver q,if timely then min (leftOver q) paid else 0⟩
def refundLimit (q : Claims) := limited (withinThree q) q
def generalRefund : Article "US:6511" :=
  ⟨checked (fun _ => true) withinThree (limited false) (limited true) refundLimit
    (fun q _ => by unfold refundLimit; cases withinThree q <;> rfl)⟩
def deemed : Article "US:6513" :=
  ⟨onFacts (fun q : Claims => (q.returnFiled.map (laterDate q.unextendedDue),
      q.deposits.map (fun p => (paidOn false q p, paidOn true q p)),leftOver q))⟩
theorem limited_by_both (q : Claims) : (refundLimit q).maximumBeforeOffsets ≤ leftOver q ∧
    (refundLimit q).maximumBeforeOffsets ≤ (refundLimit q).paidWithin := by
  simp only [refundLimit,limited]
  grind
theorem without_return (q : Claims) (no : q.returnFiled = none) :
    (refundLimit q).timely = withinTwo q ∧ (refundLimit q).startOfLookback = back q.claimOrAgencyAllowance 24 := by
  simp [refundLimit,limited,withinThree,no]
theorem election_exclusive (q : Claims) :
    (refundLimit q).maximumBeforeOffsets + min q.designatedNextYear ((q.deposits.map Deposit.dollars).sum-q.taxDue)
       ≤ (q.deposits.map Deposit.dollars).sum-q.taxDue := by
  have := (limited_by_both q).1
  unfold leftOver at this
  omega
end TaxLaw.Remedy
