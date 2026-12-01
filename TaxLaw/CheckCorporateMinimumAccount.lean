import TaxLaw.CheckCorporateMinimumBase

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace CorporateAMT

structure Regular where
  measuredPeriod : MeasureYear
  taxableNetCents : Int
  beforeCreditsExcludingInstallmentsMillionths : Nat
  deriving Repr, ToJson, DecidableEq

def regularChapter (minimumMillionths : Nat) (r : Charge) : Regular :=
  ⟨r.measuredYear, r.calculation.measuredIncomeCents,
   max minimumMillionths r.calculation.chapterTaxBeforeCreditsMillionthsOfDollar⟩

def regular (x : Account) (ubti : Option Int) : Option Regular :=
  match x with
  | .franchise y => (amount y .ordinary).map (regularChapter 0)
  | .income y => (amount y .income).map (regularChapter (floorDollars y.minimum * 1000000))
  | .unrelated organization => ubti.bind fun n =>
      (Unrelated.taxed (organization,some n)).map fun r => ⟨.current,n,r.regularMillionthsOfDollar⟩

/-- Combine the registration floor and the chapter 3 charge after the
    same-period offset. The chapter amounts arise before credits and
    exclude additions for installment obligations in §24667. -/
def BeforeCredits (floor : Nat) (r : Charge) (v : Regular) :=
  v.measuredPeriod = r.measuredYear ∧ v.taxableNetCents = r.calculation.measuredIncomeCents ∧
  v.beforeCreditsExcludingInstallmentsMillionths =
    floor + (r.calculation.chapterTaxBeforeCreditsMillionthsOfDollar - floor)

theorem same_period_only (f : Nat) (c : Charge) (v : Regular) :
    regularChapter f c = v ↔ BeforeCredits f c v := by
  cases v
  simp [regularChapter,BeforeCredits]
  grind

def RegularCharge (x : Account) (ubti : Option Int) (v : Regular) :=
  match x with
  | .franchise y => ∃ r, TaxDue y .ordinary r ∧ BeforeCredits 0 r v
  | .income y => ∃ r, TaxDue y .income r ∧ BeforeCredits (floorDollars y.minimum * 1000000) r v
  | .unrelated o => ubti = some v.taxableNetCents ∧ v.measuredPeriod = MeasureYear.current ∧
      ∃ (t : EntityIncomeLaw.Tariff) (u : Unrelated.Amount), Unrelated.TaxClass o t ∧ Unrelated.Measure t v.taxableNetCents u ∧
        v.beforeCreditsExcludingInstallmentsMillionths = u.regularMillionthsOfDollar

theorem lawful_comparator (x : Account) (n : Option Int) (v : Regular) :
    regular x n = some v ↔ RegularCharge x n v := by
  cases x with
  | franchise yr => simp [regular,RegularCharge,Option.map_eq_some_iff,charged_amount,same_period_only]
  | income yr => simp [regular,RegularCharge,Option.map_eq_some_iff,charged_amount,same_period_only]
  | unrelated o =>
    cases v
    cases g : Unrelated.chapter o with
    | none => simp [regular,RegularCharge,Unrelated.taxed,←Unrelated.charitable_tariff,g]
    | some t =>
      cases t <;> cases n <;> simp [regular,RegularCharge,Unrelated.taxed,←Unrelated.charitable_tariff,
        ←Unrelated.unrelated_rates,Unrelated.compute,g] <;> grind

structure TrustData where
  exemptionForPart11 : Relief
  separate541PartIIIAMTICents : Int
  regularFor541Millionths : Nat
  deriving Repr, FromJson, ToJson

structure Detail where
  months443 : Nat
  income : Income
  additionalTax24667e1Millionths : Nat
  additionalTax24667f2Millionths : Nat
  bankNetAnnualBasisIfShortCents : Option Int
  trust : Option TrustData
  deriving Repr, FromJson, ToJson

def twoPoint (t : Track) := t == .financial || t == .bank

def financialNet (t : Track) (r : Regular) (d : Detail) : Option Nat :=
  if !twoPoint t || r.taxableNetCents ≤ 0 then some 0
  else if d.months443 == 12 then some r.taxableNetCents.toNat
  else d.bankNetAnnualBasisIfShortCents.map Int.toNat

def SurtaxBase (t : Track) (r : Regular) (d : Detail) (b : Nat) :=
  let positive := 0 < r.taxableNetCents ∧ t ∈ [Track.bank,.financial]
  (¬positive ∧ b = 0) ∨ (positive ∧
   ((d.months443 = 12 ∧ (b : Int) = r.taxableNetCents) ∨
    (d.months443 ≠ 12 ∧ ∃ n, d.bankNetAnnualBasisIfShortCents = some n ∧ (b : Int) = max 0 n)))

theorem separate_rate_base (t : Track) (r : Regular) (d : Detail) (b : Nat) :
    financialNet t r d = some b ↔ SurtaxBase t r d b := by
  cases e : d.bankNetAnnualBasisIfShortCents <;>
    simp [SurtaxBase, financialNet, twoPoint,e] <;> grind

structure Applicable where
  tax : Comparison
  separate541ComparisonRequiringReconciliation : Option Comparison
  deriving Repr, ToJson, DecidableEq

def compareReadings (t : Track) (r : Regular) (d : Detail) (i : IncomeAmounts) (b : Nat) : Option Applicable :=
  let m := d.months443
  let part11 := fun exemption =>
    compareTaxes exemption m i.alternativeCents.toNat 665 b r.beforeCreditsExcludingInstallmentsMillionths
  if t == .unrelatedTrust then d.trust.map fun u =>
    ⟨part11 u.exemptionForPart11,
     some (compareTaxes onForm541 m u.separate541PartIIIAMTICents.toNat 700 0 u.regularFor541Millionths)⟩
  else some ⟨part11 corporateExemption,none⟩

def TaxComparison (t : Track) (r : Regular) (d : Detail) (i : IncomeAmounts) (b : Nat) (v : Applicable) :=
  let part11 := fun exemption =>
    Compared exemption d.months443 i.alternativeCents.toNat 665 b r.beforeCreditsExcludingInstallmentsMillionths v.tax
  (t ≠ .unrelatedTrust ∧ part11 corporateExemption ∧ v.separate541ComparisonRequiringReconciliation = none) ∨
  (t = .unrelatedTrust ∧ ∃ u c, d.trust = some u ∧ part11 u.exemptionForPart11 ∧
      v.separate541ComparisonRequiringReconciliation = some c ∧
      Compared onForm541 d.months443 u.separate541PartIIIAMTICents.toNat 700 0 u.regularFor541Millionths c)

theorem preserve_both_readings (t : Track) (r : Regular) (d : Detail) (i : IncomeAmounts) (b : Nat) (v : Applicable) :
    compareReadings t r d i b = some v ↔ TaxComparison t r d i b v := by
  cases v
  by_cases h : t = .unrelatedTrust <;>
    simp [compareReadings, TaxComparison, ← excess_only, h, Option.map_eq_some_iff] <;> grind

end CorporateAMT
end TaxLaw.CheckCorporate
