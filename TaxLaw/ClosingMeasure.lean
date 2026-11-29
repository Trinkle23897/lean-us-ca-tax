import TaxLaw.MeasureOrders
namespace TaxLaw.EnterpriseLaw
open Lean
open California (Date)
open Franchise (Industry)
structure Withdrawal where
   kind : Kind
   netIncomeMeasureExempt : Bool
   taxPeriod : MeasuringYear
   ended : Delivered
   stopBusiness : Date
   beforeNowIncludedInAnyTaxMeasure : Bool
   cessationTaxable : Nat
   minimumThisYear : Nat
   deriving Repr,ToJson,FromJson
def closingDates (q : Withdrawal) :=
   annualPeriod q.taxPeriod && q.stopBusiness.valid && datesOrdered q.ended &&
      (formalEnd q.ended).all (fun d =>
         d.stamp ≥ q.stopBusiness.stamp && q.taxPeriod.begins.stamp ≤ d.stamp && d.stamp ≤ q.taxPeriod.ends.stamp)
def closingCharge (k : Industry) (q : Withdrawal) :=
    k == classify q.kind && !q.netIncomeMeasureExempt &&
    (formalEnd q.ended).any fun d =>
      d.year ≥ 1973 && (k != .bank || q.stopBusiness.year < 1973)
def WrapsUp (k : Industry) (q : Withdrawal) :=
   IsIndustry q.kind k ∧ ¬q.netIncomeMeasureExempt ∧
   (∃ d, EndsOn q.ended d ∧ 1973 ≤ d.year) ∧ (k = .bank → q.stopBusiness.year < 1973)
theorem effective_ending (k : Industry) (q : Withdrawal) :
    closingCharge k q ↔ WrapsUp k q := by
   simp only [closingCharge,WrapsUp,←filing_not_delivery,←classified_as]
   cases formalEnd q.ended <;> simp;grind
-- Answers are for this article alone. Section 23153 is tested
-- independently. Sections 23181(d) and 23183.2 do not purport
-- to create or eliminate that separate minimum.
def collection (k : Industry) (q : Withdrawal) (bps : Nat) :=
    let net := if q.beforeNowIncludedInAnyTaxMeasure then 0 else onIncome q.cessationTaxable bps
    if k == .operating then max q.minimumThisYear net else net
def onDeparture (k : Industry) (q : Withdrawal) : Option (Option Nat) :=
   if !closingDates q then none
   else if closingCharge k q then (rateFor (k != .operating) q.taxPeriod).map
          (fun r => some (collection k q r.basisPoints))
   else some none
def ClosingMeasure (k : Industry) (q : Withdrawal) (v : Option Nat) :=
  closingDates q ∧
    ((¬WrapsUp k q ∧ v = none) ∨
      (WrapsUp k q ∧ ∃ r, RateApplies (k != .operating) q.taxPeriod r ∧
           v = some (max (if k = .operating then q.minimumThisYear else 0)
            (if q.beforeNowIncludedInAnyTaxMeasure then 0 else onIncome q.cessationTaxable r.basisPoints))))
theorem winding_up (k : Industry) (q : Withdrawal) (v : Option Nat) :
    onDeparture k q = some v ↔ ClosingMeasure k q v := by
  simp only [ClosingMeasure,onDeparture,←effective_ending,←selected_rate]
  cases rateFor (k != .operating) q.taxPeriod <;> simp [collection] <;> grind
theorem previous_measure_not_repeated (k : Industry) (q : Withdrawal) (n : Nat)
   (paid : q.beforeNowIncludedInAnyTaxMeasure) (charge : onDeparture k q = some (some n)) :
     n = if k = .operating then q.minimumThisYear else 0 := by
   have a := (winding_up _ _ _).mp charge
   simp [ClosingMeasure,paid] at a;grind
end TaxLaw.EnterpriseLaw
