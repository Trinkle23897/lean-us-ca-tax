import TaxLaw.SourceCompany
import TaxLaw.Imposition
namespace TaxLaw.EnterpriseLaw
open Lean
open Imposition (Company CorporateEffect)
deriving instance Repr,ToJson,FromJson for Company
deriving instance Repr,ToJson for CorporateEffect
def Tax11 (x : Company) : CorporateEffect → Prop
 | .outside => x.facts.regime = .noncorporate
 | .subjectTo882 => ¬x.facts.domestic ∧ x.facts.regime = .ordinary
 | .special s limited => x.facts.regime ≠ .noncorporate ∧ x.facts.regime ≠ .ordinary ∧
                            s = x.facts.regime ∧ (limited ↔ ¬x.facts.domestic)
 | .imposed cents dollars => x.facts.regime = .ordinary ∧ x.facts.domestic ∧
                             cents = x.taxable*21 ∧ dollars = (cents+50)/100
theorem liability_per_corporation (x : Company) (o : CorporateEffect) :
    some (Imposition.corporate x) = some o ↔ Tax11 x o := by
   simp only [Imposition.corporate,Imposition.ordinaryCorp,Imposition.refer,Imposition.normal]
   cases o <;> simp only [Tax11] <;> grind
-- Section 12 is a table of references, without an independent levy.
inductive Inquiry where
   | exemptUnrelatedTrade | accumulatedOrPersonalHolding | foreignDoubling
   | foreignWithholding | minimum
   deriving Repr,ToJson,FromJson,DecidableEq
inductive Referral where
   | section (s : Nat) | subchapterGParts1And2From531
   deriving Repr,ToJson,DecidableEq
def directs : Inquiry → Referral
   | .exemptUnrelatedTrade => .section 511
   | .accumulatedOrPersonalHolding => .subchapterGParts1And2From531
   | .foreignDoubling => .section 891
   | .foreignWithholding => .section 1442
   | .minimum => .section 55
def OtherTax (i : Inquiry) (o : Referral) :=
  (o = .section 55 ∧ i = .minimum) ∨ (o = .section 1442 ∧ i = .foreignWithholding) ∨
  (o = .section 891 ∧ i = .foreignDoubling) ∨ (o = .section 511 ∧ i = .exemptUnrelatedTrade) ∨
  (o = .subchapterGParts1And2From531 ∧ i = .accumulatedOrPersonalHolding)
theorem consult_other_part (i : Inquiry) (o : Referral) :
   some (directs i) = some o ↔ OtherTax i o := by
  cases i <;> simp [directs,OtherTax,eq_comm]
structure SeparateBooks where
   mutualSavingsNoCapitalStockShares : Bool
   authorizedByStateToIssueLifeInsurance : Bool
   conductsLifeDepartmentSeparately : Bool
   recordsKeptSeparately : Bool
   wouldBeLifeCompany816 : Bool
   businessPartialTaxWithoutDepartment : Nat
   departmentOnlyTaxUnderL : Nat
   deriving Repr,ToJson,FromJson
def replace11 (x : SeparateBooks) :=
    x.mutualSavingsNoCapitalStockShares && x.authorizedByStateToIssueLifeInsurance &&
      x.conductsLifeDepartmentSeparately && x.recordsKeptSeparately && x.wouldBeLifeCompany816
def InPlaceOf11 (x : SeparateBooks) (charge : Option Nat) :=
    let both := x.mutualSavingsNoCapitalStockShares ∧ x.authorizedByStateToIssueLifeInsurance ∧
      x.conductsLifeDepartmentSeparately ∧ x.recordsKeptSeparately ∧ x.wouldBeLifeCompany816
    (¬both ∧ charge = none) ∨
      (both ∧ charge = some (x.businessPartialTaxWithoutDepartment+x.departmentOnlyTaxUnderL))
def sumInstead (x : SeparateBooks) :=
    if replace11 x then some (x.businessPartialTaxWithoutDepartment+x.departmentOnlyTaxUnderL) else none
theorem split_departments (x : SeparateBooks) (n : Option Nat) :
    some (sumInstead x) = some n ↔ InPlaceOf11 x n := by
   unfold sumInstead replace11 InPlaceOf11;grind
theorem savings_replace11 (x : SeparateBooks) (n b : Nat) (ok : sumInstead x = some n) :
   n = x.businessPartialTaxWithoutDepartment+x.departmentOnlyTaxUnderL ∧
    Imposition.corporate ⟨⟨if replace11 x then .savings594 else .ordinary,true⟩,b⟩ = .special .savings594 false := by
   unfold sumInstead at ok
   split at ok <;> simp_all [Imposition.corporate,Imposition.ordinaryCorp,Imposition.refer]
end TaxLaw.EnterpriseLaw
