import TaxLaw.FuelEnforcement
import TaxLaw.QuarterReceipts
import TaxLaw.MedicalProducts
namespace TaxLaw.RetailExcise
open SourceReading Procedure Merchants Lean
/-- RTC §§34011.1–2. Date of sale controls the rate and the vendor period. -/
def rate (d : Date) : Option Nat :=
 if !d.valid || d.stamp < 20230101 || d.stamp ≥ 20280701 then none
 else if 20250701 ≤ d.stamp && d.stamp < 20251001 then some 190000 else some 150000
def futurePPM (candidate : Nat) :=
 min 190000 (150000 + (candidate + 1250) / 2500 * 2500)
theorem biennial_limit (c : Nat) :
 futurePPM c ≤ 190000 ∧ futurePPM c % 2500 = 0 := by unfold futurePPM; omega
theorem emergency_window (d : Date) :
 rate d = some 190000 ↔ d.valid = true ∧ 20250701 ≤ d.stamp ∧ d.stamp < 20251001 := by
 simp [rate]; grind
structure Approval where
 dccWaiverApprovedIncludingConditional : Bool
 cdtfaNotice : Date
 agencyNotifiedOfLoss : Option Date
 deriving Repr,ToJson,FromJson
def eligible (d : Date) (a : Approval) :=
 let start := SalesAct.nextQuarter a.cdtfaNotice
 a.dccWaiverApprovedIncludingConditional && a.cdtfaNotice.valid && d.valid &&
 d.stamp≥20230101 && d.stamp≤20251231 &&
 start.stamp≤d.stamp && d.stamp<(months start 12).stamp &&
 (match a.agencyNotifiedOfLoss with
 | none => true
 | some u => u.valid && u.stamp≥a.cdtfaNotice.stamp && d.stamp<(SalesAct.nextQuarter (SalesAct.nextQuarter u)).stamp)
def retainCents (d : Date) (licensed : Bool) (notice : Option Approval) (tax : Nat) :=
 if licensed && notice.any (eligible d) then (tax+2)/5 else 0
theorem vendor_sunset (d : Date) (l : Bool) (n : Option Approval) (v : Nat) (h : 20251231 < d.stamp) :
 retainCents d l n v = 0 := by
 have h' : ¬ d.stamp≤20251231 := by omega
 cases n <;> simp [retainCents,eligible,h']
theorem remittance_balances (d : Date) (l : Bool) (n : Option Approval) (v excess : Nat) :
 let retained := retainCents d l n v
 v+excess-retained + retained = v+excess := by
 simp only [retainCents]; split <;> omega
def relieved (remitted receipt : Bool) := remitted || receipt
theorem buyer_discharge (r a : Bool) :
 relieved r a = true ↔ r = true ∨ a = true := by simp [relieved]
def debt (required excessive returned : Nat) := required+(excessive-returned)
def vendor : Article "CA:34011.1" :=
 ⟨onFacts (fun v : Date × Bool × Option Approval × Nat => retainCents v.1 v.2.1 v.2.2.1 v.2.2.2)⟩
def retailerDebt : Article "CA:34012.3" :=
 ⟨direct (fun v : Date × Nat × Nat × Nat => v.1.valid && v.1.stamp≥20230101)
  (fun v => debt v.2.1 v.2.2.1 v.2.2.2)⟩
end TaxLaw.RetailExcise
