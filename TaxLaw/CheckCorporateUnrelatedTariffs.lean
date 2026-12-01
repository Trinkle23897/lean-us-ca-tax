import TaxLaw.CheckCorporateSeparateDuties
import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.WhichUnrelatedIncomeTax

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Unrelated

open EntityIncomeLaw (FormOfTaxpayer Tariff caTariff)

inductive Status where
  | recognizedByFTB | exemptByStatute | applicationPending | denied | revoked | suspended | neverExempt
  deriving Repr, ToJson, FromJson, DecidableEq

structure Organization where
  stateExemptionInTaxYear : Status
  form : FormOfTaxpayer
  deriving Repr, ToJson, FromJson

def chapter (x : Organization) : Option Tariff :=
  let form := caTariff x.form
  if form == .outside then some .outside else
    match x.stateExemptionInTaxYear with
    | .applicationPending => none
    | .recognizedByFTB | .exemptByStatute => some form
    | _ => some .outside

def Eligible (s : Status) := s = .recognizedByFTB ∨ s = .exemptByStatute
def HasRate (f : FormOfTaxpayer) := f ∉ [FormOfTaxpayer.bankOrFinancialCorporation, .other]

def TaxClass (x : Organization) (t : Tariff) :=
  (HasRate x.form → x.stateExemptionInTaxYear ≠ .applicationPending) ∧
  (t = .fiduciary ↔ Eligible x.stateExemptionInTaxYear ∧ x.form = .ordinaryTrust) ∧
  (t = .corporate ↔ Eligible x.stateExemptionInTaxYear ∧
    x.form ∈ [FormOfTaxpayer.corporation,.association,.businessTrust])

theorem charitable_tariff (x : Organization) (t : Tariff) : chapter x = some t ↔ TaxClass x t := by
  cases h : x.stateExemptionInTaxYear <;> cases k : x.form <;> cases t <;>
    simp [chapter,TaxClass,Eligible,HasRate,caTariff,h,k]

/-- Use the published bracket and base, retaining the tax in millionths
    of a dollar. Form 109 Schedule for Trusts uses the singles bands. -/
def marginal (b : California.Band) (cents : Nat) :=
  10000 * b.base.toNat + (cents - b.lower.toNat * 100) * (10 * b.rate.toNat)

def trustCharge (rows : List California.Band) (cents : Nat) :=
  ((rows.find? (fun b => b.lower.toNat * 100 < cents)).map (marginal · cents)).getD 0

def InBracket (cents charge : Nat) : List California.Band → Prop
  | [] => charge = 0
  | b :: rest =>
      (100*b.lower.toNat < cents ∧ charge = 10000*b.base.toNat +
        (10*b.rate.toNat)*(cents - 100*b.lower.toNat)) ∨
      (cents ≤ 100*b.lower.toNat ∧ InBracket cents charge rest)

theorem highest_matching_band (bs : List California.Band) (c n : Nat) :
    trustCharge bs c = n ↔ InBracket c n bs := by
  induction bs with
  | nil => simp [trustCharge,InBracket,eq_comm]
  | cons b bs ih =>
    by_cases h : b.lower.toNat*100 < c <;>
      simp [trustCharge,InBracket,←ih,List.find?,h,marginal,Nat.mul_comm] <;> grind

structure Amount where
  route : Tariff
  regularMillionthsOfDollar : Nat
  deriving Repr, DecidableEq, ToJson

def compute (t : Tariff) (c : Int) : Amount :=
  match t with
  | .outside => ⟨t,0⟩
  | .corporate => ⟨t,c.toNat * 884⟩
  | .fiduciary => ⟨t,trustCharge (California.bands .single) c.toNat⟩

def Measure (t : Tariff) (c : Int) (v : Amount) := v.route = t ∧
  match t with
  | .outside => v.regularMillionthsOfDollar = 0
  | .corporate => v.regularMillionthsOfDollar = 884 * c.toNat
  | .fiduciary => InBracket c.toNat v.regularMillionthsOfDollar (California.bands .single)

theorem unrelated_rates (t : Tariff) (c : Int) (v : Amount) : compute t c = v ↔ Measure t c v := by
  cases t <;> cases v <;> simp [compute,Measure,←highest_matching_band,Nat.mul_comm,eq_comm]

def taxed (x : Organization × Option Int) : Option Amount :=
  (chapter x.1).bind fun t =>
    if t == .outside then some ⟨.outside,0⟩ else x.2.map (compute t)

theorem imposition_on_ubti (x : Organization × Option Int) (v : Amount) :
    taxed x = some v ↔ TaxClass x.1 v.route ∧
      ((v.route = .outside ∧ v.regularMillionthsOfDollar = 0) ∨
       (v.route ≠ .outside ∧ ∃ c, x.2 = some c ∧ Measure v.route c v)) := by
  simp only [taxed, Option.bind_eq_some_iff, ←charitable_tariff]
  cases t : chapter x.1 with
  | none => simp
  | some rate =>
    cases rate <;> cases v <;> cases x.2 <;>
      simp [unrelated_rates, Measure] <;> grind

def exemptTrust : Organization := ⟨.recognizedByFTB,.ordinaryTrust⟩
def ubti := established "核实加州免税决定及本州课税的无关营业所得" imposition_on_ubti (exemptTrust,some 2626400)
def incomeSubstitutions := established "" EntityIncomeLaw.which_512 (.special 17)

theorem business_and_ordinary_trust :
    taxed (exemptTrust,some 2626400) = some ⟨.fiduciary,414490000⟩ ∧
    taxed (⟨.recognizedByFTB,.businessTrust⟩,some 2626400) = some ⟨.corporate,2321737600⟩ ∧
    taxed (⟨.applicationPending,.ordinaryTrust⟩,some 2626400) = none := by decide +kernel

end Unrelated
end TaxLaw.CheckCorporate
