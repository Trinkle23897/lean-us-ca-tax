import TaxLaw.TableElection
import TaxLaw.Imposition
import TaxLaw.StateBandIndex
namespace TaxLaw.Assess
open Lean
open Imposition
open TaxCode.Individual (Filing)
-- Scope includes any person's income, resident or nonresident, and
-- direct and caused levies and collections by all the named bodies.
inductive Issuer where
  | city | county | cityAndCounty | governmentalSubdivision | district
  | publicCorporation | quasiPublicCorporation | municipalCorporation | other
  deriving Repr,ToJson,FromJson,DecidableEq
structure LocalCharge where
  issuer : Issuer
  causingLevyOrCollectionOnAnyIncome : Bool
  onBusinessLicense : Bool
  measuredByGrossReceipts : Bool
  otherwiseAuthorized : Bool
  deriving Repr,ToJson,FromJson
def prohibited (x : LocalCharge) := Taxable.prohibits
   ⟨x.issuer != .other,x.causingLevyOrCollectionOnAnyIncome,
      x.onBusinessLicense && x.measuredByGrossReceipts && x.otherwiseAuthorized⟩
def LocalBar (x : LocalCharge) (v : Bool) :=
  v ↔ x.issuer ≠ .other ∧ x.causingLevyOrCollectionOnAnyIncome ∧
    ¬(x.onBusinessLicense ∧ x.measuredByGrossReceipts ∧ x.otherwiseAuthorized)
theorem local_prohibition (x : LocalCharge) (v : Bool) :
   some (prohibited x) = some v ↔ LocalBar x v := by
   simp [prohibited,Taxable.prohibits,LocalBar];grind

deriving instance Repr,ToJson,FromJson for Reduction,StateTax
deriving instance Repr,ToJson for StateEffect
def ExtraTax (q : StateTax) : Option StateEffect → Prop
  | none => q.begins < 20050101 ∨ q.taxable ≤ 1000000
  | some y => 20050101 ≤ q.begins ∧ 1000000 < q.taxable ∧ y.denied = q.asserted ∧
      y.assessedAs = (if q.administeringUnderPart10point2 then 17041 else 17043) ∧
      (y.surchargeCents : Int) = q.taxable - 1000000 ∧
      y.dollarsOn540 = (q.taxable - 1000000 + 50) / 100
theorem add_after_credits (q : StateTax) (v : Option StateEffect) :
   some (stateTax q) = some v ↔ ExtraTax q v := by
   simp only [stateTax,Option.some.injEq]
   by_cases h : triggered q <;> simp only [h,↓reduceIte] <;> unfold triggered at h
   all_goals rcases v with _|⟨a,b,c,d⟩ <;> simp [finding,ExtraTax,California.behavioralHealth,California.pos] <;> grind

structure JointAmount where
  eligibleJoint18521OrSurvivor17046 : Filing
  taxable : Nat
  deriving Repr,ToJson,FromJson
structure JointTaxes where
  doubleTaxOnHalfInMills : Int
  on2025FormInDollars : Int
  unsplit17043InDollars : Int
  deriving Repr,ToJson,DecidableEq
def jointTaxes (j : JointAmount) : Option JointTaxes :=
  let f := j.eligibleJoint18521OrSurvivor17046
  if f == .mfj || f == .qss then
    some ⟨Taxable.marginal 1 (PriceIndex.stateBands f) j.taxable,California.regularTax f j.taxable,
           California.behavioralHealth j.taxable⟩
  else none
def JointTax (j : JointAmount) : Option JointTaxes → Prop
  | none => j.eligibleJoint18521OrSurvivor17046 ≠ .mfj ∧ j.eligibleJoint18521OrSurvivor17046 ≠ .qss
  | some v =>
    (j.eligibleJoint18521OrSurvivor17046 = .mfj ∨ j.eligibleJoint18521OrSurvivor17046 = .qss) ∧
    v.doubleTaxOnHalfInMills = Taxable.marginal 2 (California.bands .single) j.taxable ∧
    v.on2025FormInDollars = California.schedule (California.bands .mfj) (California.taxInput j.taxable) ∧
    v.unsplit17043InDollars = California.percent (max 0 ((j.taxable:Int)-1000000)) 1
theorem split_before_rounding (j : JointAmount) (y : Option JointTaxes) :
    some (jointTaxes j) = some y ↔ JointTax j y := by
  have eq : California.bands .qss = California.bands .mfj := rfl
  have w := (Taxable.twice_half (j.taxable:Int)).1
  cases s : j.eligibleJoint18521OrSurvivor17046 <;> rcases y with _|⟨a,b,c⟩ <;>
    simp [JointTax,jointTaxes,s,PriceIndex.print_schedule,PriceIndex.unindexed_extra,
      California.regularTax,eq,w] <;> grind
end TaxLaw.Assess
