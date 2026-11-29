import TaxLaw.GroupInterestPenalty
namespace TaxLaw.BondLaw
open Lean
theorem part_of_whole (a b : Rat) (p : 0≤a) (q : 0<b) (r : a≤b) :
 0≤a/b ∧ a/b≤1 := by
 have m:=Rat.div_lt_iff (a:=a) (c:=(0:Rat)) q
 have n:=Rat.lt_div_iff (a:=(1:Rat)) (b:=a) q
 grind
theorem part_of_accounts (a b : Nat) (h : b>0) (s : a≤b) :
 0≤(a:Rat)/b ∧ (a:Rat)/b≤1 :=
 part_of_whole _ _ Rat.natCast_nonneg (Rat.natCast_pos.mpr h) (Rat.natCast_le_natCast.mpr s)
theorem share_bound (x : Members) (h : memberData x) :
 0≤relatedPart x ∧ relatedPart x≤1 := by
 simp [memberData] at h
 have a:=part_of_accounts (x.ownGroupPremium-x.includesAffiliateAssumptionsOriginatingOutside)
  x.totalWeightedPremium (by omega) (by omega)
 have b:=part_of_accounts (exposure x.groupRisk) (exposure x.totalRisk) (by omega) (by omega)
 unfold relatedPart premiumPart riskPart
 grind
theorem premium_bound (x : Insurers) (h : computed x) :
 0≤dividendWeight x ∧ dividendWeight x≤1 := by
 have i:0<averages x.all25105 false:=by simp [computed] at h;grind
 unfold dividendWeight eligibleWeight
 split
 · decide
 split
 · apply part_of_whole <;> grind
 · decide
theorem largest_not_sum (x : AffiliateLoan) (ok : ratiosReady x) :
 let r:=affiliateShare x.memberExposure?
 let s:=1-dividendWeight x.ratios
 let n:Rat:=x.paidOrIncurred
 n*deniedRatio x=max (n*r) (n*s) ∧ 0≤n*deniedRatio x ∧ n*deniedRatio x≤n := by
 have nonneg : (0:Rat)≤(x.paidOrIncurred:Rat) := Rat.natCast_nonneg
 have q:=premium_bound x.ratios (by simp [ratiosReady] at ok;grind)
 have p: 0≤affiliateShare x.memberExposure? ∧ affiliateShare x.memberExposure?≤1 := by
  cases h:x.memberExposure? with
  | none=>simp [affiliateShare];decide
  | some y=>
    have d:=share_bound y (by simp [ratiosReady,h] at ok;grind)
    simpa [affiliateShare] using d
 have k (m a b : Rat) (f : 0≤m) (r : 0≤a ∧ a≤1) (s : 0≤b ∧ b≤1) :
    m*max b a = max (m*a) (m*b) ∧ 0≤m*max b a ∧ m*max b a≤m := by
   have o {a b : Rat} (h:a≤b) : m*a≤m*b:=Rat.mul_le_mul_of_nonneg_left h f
   have p₁:=o r.1
   have p₂:=o r.2
   have p₃:=o s.1
   have p₄:=o s.2
   by_cases j:b≤a
   · have w:=o j;grind
   · have w:=o (show a≤b by grind);grind
 exact k _ _ _ nonneg p (by grind)
end TaxLaw.BondLaw
