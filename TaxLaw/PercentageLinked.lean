import TaxLaw.PercentageRetail
import TaxLaw.SaltLimits
import TaxLaw.CouponRate
import TaxLaw.TribalQualification
namespace TaxLaw.Portion
open Lean
open Quoted
open TaxCode.Individual

theorem reduced_salt (f : Filing) (m : Int) :
    let excess := (m - 500000/OptionalSales.denom f).toNat
    interpret (.percentage ⟨.digits 30 0,""⟩) (some true) (observed 30 100 excess) =
       component 30 100 excess ∧
    B.saltCap f m = roundDollar
      (max 10000 (40000-(rounded 30 100 excess : Int))) (OptionalSales.denom f) := by
  refine ⟨scalar (by decide) rfl (by decide) rfl,?_⟩
  rw [←OptionalSales.irs_equals_federal f m]
  have q (t : Int) : (if m ≤ t then 0 else roundDollar (30*(m-t)) 100) =
      (rounded 30 100 (m-t).toNat : Int) := by
    unfold roundDollar rounded
    split <;> omega
  simp only [OptionalSales.cap2025,q]

theorem bond_discount (q : Coupon.Note) (modern : q.bought.stamp ≥ 19910808) :
    let basis := q.dueCents*Coupon.completeYears q
    interpret (.percentage ⟨.printed 0 .quarter true,""⟩) (some true) (observed 1 400 basis) =
      component 1 400 basis ∧
    (Coupon.tiny q = true ↔ 400*Coupon.total q < basis) ∧
    (400*Coupon.total q < basis → (Coupon.divide q true).taxableOID = 0) := by
  refine ⟨scalar (by decide) rfl (by decide) rfl,?_,?_⟩
  · simp [Coupon.tiny,modern]
  · intro h
    exact ((Coupon.narrow_exceptions q).2.1 (by simp [Coupon.tiny,modern,h])).2.1

private theorem proportion95 (n y : Nat) :
    interpret (.percentage ⟨.digits 95 0,"or more"⟩) (some true) (observed 95 100 n (some y)) =
      component 95 100 n (some (decide (19*n ≤ 20*y))) := by
  rw [tester (.digits 95 0) "or more" n y 95 100 (by decide) rfl .ge (by decide) (by decide)]
  have ok : (↑y : Int)*(↑(100:Nat) : Int) ≥ (95:Nat)*↑n ↔ 19*n ≤ 20*y := by omega
  simp only [California.Statute.Comparison.test,ok]

theorem facility_costs (g : Tribal.Government) (b : Alt.Bond) (f : Tribal.Factory)
    (ok : Tribal.qualifiedManufacturing g b f = some true) :
    let n := Tribal.net b.uses.proceeds f
    interpret (.percentage ⟨.digits 95 0,"or more"⟩) (some true)
      (observed 95 100 n (some (Tribal.used n f))) = component 95 100 n (some true) := by
  have v := ((Tribal.six_requirements ..).mp ok).1
  have c := ((Tribal.two_uses g b f v).mp ok).1
  simp [proportion95,c]

theorem facility_location (g : Tribal.Government) (b : Alt.Bond) (f : Tribal.Factory)
    (ok : Tribal.qualifiedManufacturing g b f = some true) :
    let n := Tribal.net b.uses.proceeds f
    interpret (.percentage ⟨.digits 95 0,"or more"⟩) (some true)
      (observed 95 100 n (some (Tribal.landed f))) = component 95 100 n (some true) := by
  have v := ((Tribal.six_requirements ..).mp ok).1
  have c := ((Tribal.two_uses g b f v).mp ok).2.2.1
  simp [proportion95,c]
end TaxLaw.Portion
