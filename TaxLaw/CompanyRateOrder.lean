import TaxLaw.NonprofitRelief
namespace TaxLaw.EnterpriseLaw
open Lean
open California (Date)
open Franchise (Industry)
deriving instance Repr,ToJson,FromJson for Industry
-- Section 23183(b) removes even a bank-owned leasing subsidiary
-- from the class of financial corporations. It does not reclassify banks.
structure Kind where
   otherwiseClassed : Industry
   principallyLeasesTangiblePersonalProperty : Bool
   deriving Repr,ToJson,FromJson
def classify (k : Kind) : Industry :=
   if k.otherwiseClassed == .financing && k.principallyLeasesTangiblePersonalProperty
   then .operating else k.otherwiseClassed
def IsIndustry (k : Kind) : Industry → Prop
   | .bank => k.otherwiseClassed = .bank
   | .financing => k.otherwiseClassed = .financing ∧ ¬k.principallyLeasesTangiblePersonalProperty
   | .operating => k.otherwiseClassed = .operating ∨
                  (k.otherwiseClassed = .financing ∧ k.principallyLeasesTangiblePersonalProperty)
theorem classified_as (k : Kind) (j : Industry) : some (classify k) = some j ↔ IsIndustry k j := by
   cases v : k.otherwiseClassed <;> cases j <;> simp [classify,IsIndustry,v];grind
structure MeasuringYear where
   begins : Date
   ends : Date
   deriving Repr,ToJson,FromJson
def annualPeriod (y : MeasuringYear) :=
   y.begins.valid && y.ends.valid && y.begins.stamp ≤ y.ends.stamp &&
     civilDay y.ends < civilDay y.begins+371
def Banded (a b c : Nat) :=
  (b ≤ 19730630 ∧ c = 760) ∨ (19730630 < b ∧ b < 19800101 ∧ c = 900) ∨
  (19800101 ≤ b ∧ b < 19870101 ∧ c = 960) ∨
  (19870101 ≤ b ∧ a < 19970101 ∧ c = 930) ∨ (19970101 ≤ a ∧ c = 884)
theorem reads_schedule (a b c : Nat) (h : a ≤ b) : CorpContact.rate a b = c ↔ Banded a b c := by
  have x := CorpContact.specified_year a b h
  unfold Banded;grind
structure Rate where
  basisPoints : Nat
  changeOf1997WithoutProration24251 : Bool
  deriving Repr,DecidableEq,ToJson
def rateFor (bankOrFinance : Bool) (y : MeasuringYear) : Option Rate :=
   if !annualPeriod y then none else
   let first := y.begins.stamp
   let last := y.ends.stamp
   let b := if bankOrFinance then CorpContact.financial first last else some (CorpContact.rate first last)
   b.map fun k => ⟨k,decide (19970101 ≤ first)⟩
def RateApplies (financial : Bool) (y : MeasuringYear) (r : Rate) :=
   annualPeriod y ∧ (financial → 19951231 ≤ y.ends.stamp) ∧
   (r.changeOf1997WithoutProration24251 ↔ 19970101 ≤ y.begins.stamp) ∧
     ∃ n, Banded y.begins.stamp y.ends.stamp n ∧ r.basisPoints = n + if financial then 200 else 0
theorem selected_rate (k : Bool) (y : MeasuringYear) (r : Rate) :
   rateFor k y = some r ↔ RateApplies k y r := by
  by_cases ok : annualPeriod y
  · have t : y.begins.stamp ≤ y.ends.stamp := by simp [annualPeriod] at ok;grind
    cases r;cases k <;>
      simp [rateFor,RateApplies,ok,CorpContact.financial,←reads_schedule _ _ _ t] <;> grind
  · simp [RateApplies,rateFor,ok]
def calendar25 : MeasuringYear := ⟨⟨2025,1,1⟩,⟨2025,12,31⟩⟩
theorem measuring_2025 :
   rateFor true calendar25 = some ⟨1084,true⟩ ∧ rateFor false calendar25 = some ⟨884,true⟩ := by decide +kernel
end TaxLaw.EnterpriseLaw
