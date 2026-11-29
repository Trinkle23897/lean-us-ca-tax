import TaxLaw.GroupExamples
import TaxLaw.PriorityWages
namespace TaxLaw.TradeParts
open Lean
open TaxCode.Individual

-- None of the §864(c) substitutions make a disallowed item
-- deductible. Puerto Rico is domestic here only if ALL such QBI
-- is subject to §1. Source and ECI determinations are external.
def places (continentalOrOtherECI prConnected prAllTaxed : Bool) :=
  continentalOrOtherECI || (prConnected && prAllTaxed)

def amount (us pr taxed allowed : Bool) (kind : QBI.Item) (n : Int) :=
  QBI.includeAmount ⟨kind,places us pr taxed,allowed,n⟩

theorem income_source (us pr taxed allowed : Bool) (kind : QBI.Item) (n : Int) :
    amount us pr taxed allowed kind n ≠ 0 ↔
      (us ∨ (pr ∧ taxed)) ∧ allowed ∧ QBI.includible kind ∧ n ≠ 0 := by
  simp [amount,QBI.includeAmount,places]

-- Include patronage (not a dividend for the exclusion). Commodity
-- and FX items outside the exclusions are classified ordinary.
theorem excluded_payments (v : Int) :
    let net := fun k => amount true false false true k v
    [QBI.Item.capital,.dividend,.otherInterest,.excluded954CD,.notional,.otherAnnuity,
      .attachedToExclusion,.reasonablePay,.guaranteedServices,.regulated707aServices,.deductibleTip224].map net =
      List.replicate 11 0 ∧
    [QBI.Item.patron1385,.relatedInterest,.hedge1221,.businessAnnuity].map net = [v,v,v,v] := ⟨rfl,rfl⟩

theorem field_and_employment (q : QBI.Unit) :
    QBI.rejected {q with employee := true} = true ∧
    (QBI.specified q.field ↔ q.field ≠ .engineering ∧ q.field ≠ .architecture ∧ q.field ≠ .other) := by
  refine ⟨rfl,?_⟩
  cases q.field <;> decide

theorem portfolio (p : QBI.PublicPartnership) (v : QBI.REIT) :
    (p.publiclyTradedNotCorporate → QBI.ptp p = (p.items.map QBI.includeAmount).sum+p.disposition751aNet) ∧
    (p.publiclyTradedNotCorporate = false → QBI.ptp p = 0) ∧
    (QBI.countREIT v > 0 ↔ v.dividendOrRICReported > 0 ∧ v.eligibleDaysIn91AroundEx > 45 ∧
      v.requiredToPayRelatedAmount = false ∧ v.isCapitalOrQualifiedDividend = false) := by
  simp [QBI.ptp,QBI.countREIT]; grind

-- §199A(a),(b)(1),(c)(2). Prior business losses are used by the
-- ordinary columns only. Failing the income cap is not a new loss.
theorem two_baskets (v : QBI.ReturnFacts) :
    let d := QBI.worksheet v.filing v.taxableBefore v.netCapitalDividends v.data
    let rows := v.data.columns.map (QBI.consolidate v.filing v.taxableBefore)
    (v.corporation → QBI.underA v = 0) ∧
    (v.corporation = false → QBI.underA v =
      min ((d.allocation.map QBI.Component.eligible).sum +
        QBI.fifth (d.reitAndPTP.beforeLoss - v.data.reitPTPCarry).toNat)
        (QBI.fifth (v.taxableBefore-v.netCapitalDividends))) ∧
    d.businessLossForward = QBI.negative rows+v.data.lossCarry-QBI.positive rows := by
  intro d rows
  refine ⟨?_,?_,rfl⟩
  · intro h; simp [QBI.underA,h]
  · intro h; simp only [QBI.underA,h,Bool.false_eq_true,↓reduceIte]; rfl

-- §199A(b)(3)(B) and (d)(3) operate on different quantities.
-- The SSTB phase-out applies to items INCLUDING losses, pay and UBIA.
theorem in_band (y : Priority.Period) (f : Filing) (ti : Nat) (v a b : Int)
    (lo : y.start f < (ti:Int)) (hi : (ti:Int) ≤ y.start f+y.band f) :
    Priority.parts y f ti true v = v*(y.start f+y.band f-ti)/y.band f ∧
    (b < a → Priority.phased y f ti a b = a-roundDollar ((a-b)*(ti-y.start f)) (y.band f)) ∧
    (a ≤ b → Priority.phased y f ti a b = a) := by
  have beyond : ¬ (ti:Int) ≤ y.start f := by omega
  constructor
  · by_cases top : (ti:Int) < y.start f+y.band f
    · simp [Priority.parts,beyond,top]
    · simp [Priority.parts,beyond,top,show y.start f+y.band f-ti = 0 by omega]
  exact ⟨by intro n; simp [Priority.phased,beyond,hi,n],
    by intro n; simp [Priority.phased,beyond,hi,show ¬ b < a by omega]; omega⟩
end TaxLaw.TradeParts
