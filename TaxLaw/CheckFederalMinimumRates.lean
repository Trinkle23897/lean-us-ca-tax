import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalMinimumBasis

namespace TaxLaw.CheckFederalMinimumRates
open Lean StatutoryCheck

open MinimumLaw (Schedule figures)
open CheckFederalOrdinary (Owner)
open CheckFederalRateBands (Mix)
open CheckFederalMinimumBasis (schedule table)

def cutoffs : Schedule → Nat × Nat
  | .estateTrust => (3250,15900)
  | .living f => ((TaxCode.Individual.C.maxZeroRate f).toNat,(TaxCode.Individual.C.max15Rate f).toNat)

def publishedRates : Schedule → Nat × Nat
  | .estateTrust => (3250,15900)
  | .living .single => (48350,533400)
  | .living .mfs => (48350,300000)
  | .living .mfj | .living .qss => (96700,600050)
  | .living .hoh => (64750,566700)

theorem preferential_limits (s : Schedule) : cutoffs s = publishedRates s := by
  cases s with
  | estateTrust => decide
  | living f => cases f <;> decide +kernel

def overall (m : Mix) := m.capital+m.qualifiedDividends
def adjusted (m : Mix) := overall m - min m.capital (m.collectiblesAnd1202 + m.unrecaptured1250)

def occupied (o : Owner) (t : Nat) (m : Mix) : Nat × Nat :=
  (t-adjusted m,(CheckFederalRateBands.compute o t m).ordinaryDollars)

def regularBands (o : Owner) (t : Nat) (m : Mix) : Nat × Nat :=
  (t-(m.capital-m.unrecaptured1250-m.collectiblesAnd1202+m.qualifiedDividends),
   (CheckFederalRateBands.required o t m).ordinaryDollars)

theorem use_regular_brackets (o : Owner) (t : Nat) (m : Mix) :
    occupied o t m = regularBands o t m := by
  simp [occupied,regularBands,CheckFederalRateBands.all_filers,adjusted,overall]
  omega

-- The base is in quarter dollars, amounts of tax in 1/400 dollars.
def ordinary (s : Schedule) (n : Nat) :=
  let first := 4*(figures false s).breakpoint.toNat
  if n ≤ first then n*26 else n*28-2*first

def layers (s : Schedule) (n : Nat) :=
  let cutoff := (table s).breakpoint.toNat*4
  26 * min n cutoff + 28 * (n-cutoff)

theorem both_rates (s : Schedule) (n : Nat) : ordinary s n = layers s n := by
  simp only [ordinary,CheckFederalMinimumBasis.indexed_limits,layers]
  split <;> omega

structure Portions where
  ordinary4 : Nat
  zero4 : Nat
  fifteen4 : Nat
  twenty4 : Nat
  twentyFive4 : Nat
  deriving Repr, DecidableEq, ToJson

-- Form 6251 lines 16–37. Alternative gains and basis amounts
-- determine which income qualifies. Regular income fills the brackets.
def divide (n : Nat) (a : Mix) (room0 room15 : Nat) : Portions :=
  let pref := adjusted a
  let all := min (overall a) (pref+a.unrecaptured1250)
  let b := Capital.allocate n pref all room0 room15
  ⟨b.ordinary.toNat,b.zero.toNat,b.fifteen.toNat,b.twenty.toNat,b.twentyFive.toNat⟩

-- §55(b)(3)(A)–(E).
def byRates (n : Nat) (a : Mix) (room0 room15 : Nat) : Portions :=
  let g := a.capital+a.qualifiedDividends
  let net := a.capital-a.collectiblesAnd1202-a.unrecaptured1250+a.qualifiedDividends
  let ordinary := n - min g (net+a.unrecaptured1250)
  let eligible := min net n
  let z := min room0 eligible
  let m := min room15 (eligible-z)
  let high := eligible-(z+m)
  ⟨ordinary,z,m,high,n-(ordinary+z+m+high)⟩

theorem gain_cap (n : Nat) (a : Mix) (room0 room15 : Nat) :
    divide n a room0 room15 = byRates n a room0 room15 := by
  have h : a.capital-a.collectiblesAnd1202-a.unrecaptured1250+a.qualifiedDividends = adjusted a := by
    unfold adjusted overall
    omega
  have hp : adjusted a ≤ overall a := by unfold adjusted; omega
  simp only [byRates,h,←show overall a = a.capital+a.qualifiedDividends from rfl,
    divide,Capital.allocate,Portions.mk.injEq]
  omega

theorem every_quarter_accounted (n : Nat) (a : Mix) (l u : Nat) :
    let r := divide n a l u
    r.ordinary4+r.zero4+r.fifteen4+r.twenty4+r.twentyFive4 = n := by
  simp only [gain_cap,byRates]; omega

def quarters (m : Mix) : Mix :=
  ⟨4*m.capital,4*m.qualifiedDividends,4*m.collectiblesAnd1202,4*m.unrecaptured1250⟩

structure Charge where
  portions : Portions
  plain400 : Nat
  ceiling400 : Nat
  offset400 : Nat
  beforeForeignCredit400 : Nat
  deriving Repr, DecidableEq, ToJson

def beforeCredit (s : Schedule) (used : Nat × Nat) (excess stack : Nat)
    (alternative : Mix) : Charge :=
  let edges := cutoffs s
  let z := edges.1-used.1
  let m := edges.2-(z+used.2)
  let x := quarters alternative
  let clipped := if stack == 0 then x else CheckFederalPersonalRates.stacked excess x
  let n := excess+4*stack
  let p := divide n clipped (4*z) (4*m)
  let full := ordinary s n
  let capped := ordinary s p.ordinary4+15*p.fifteen4+20*p.twenty4+25*p.twentyFive4
  let baseline := ordinary s (4*stack)
  ⟨p,full,capped,baseline,min full capped - baseline⟩

def tentative (s : Schedule) (used : Nat × Nat) (excess stack : Nat)
    (alternative : Mix) : Charge :=
  let untaxed := 4*(publishedRates s).1-4*used.1
  let middle := (publishedRates s).2*4-4*used.2-untaxed
  let am := if stack > 0 then CheckFederalPersonalRates.preserve excess (quarters alternative)
    else quarters alternative
  let all := 4*stack+excess
  let p := byRates all am untaxed middle
  let full := layers s all
  let limited := p.twentyFive4*25+p.twenty4*20+p.fifteen4*15+layers s p.ordinary4
  let removed := layers s (4*stack)
  ⟨p,full,limited,removed,min (limited-removed) (full-removed)⟩

theorem minimum_with_foreign_stacking (s : Schedule) (used : Nat × Nat)
    (excess stack : Nat) (alt : Mix) :
    beforeCredit s used excess stack alt = tentative s used excess stack alt := by
  have z : 4*(publishedRates s).1-4*used.1 = 4*((publishedRates s).1-used.1) := by omega
  have f : (publishedRates s).2*4-4*used.2-4*((publishedRates s).1-used.1) =
      4*((publishedRates s).2-((publishedRates s).1-used.1+used.2)) := by omega
  have k : (if stack == 0 then quarters alt else CheckFederalPersonalRates.stacked excess (quarters alt)) =
      (if stack > 0 then CheckFederalPersonalRates.preserve excess (quarters alt) else quarters alt) := by
    rw [CheckFederalPersonalRates.excess_first]
    grind
  simp only [beforeCredit,tentative,preferential_limits,both_rates,gain_cap,k,z,f,
    Nat.add_comm excess,Charge.mk.injEq,true_and]
  omega

theorem alternative_gains_and_rates :
    (beforeCredit (.living .single) (120000,100000) 1200000 0
      ⟨110000,10000,30000,10000⟩).portions = ⟨840000,0,320000,0,40000⟩ ∧
    (beforeCredit (.living .single) (100000,100000) 40000 100000
      ⟨30000,30000,0,0⟩).beforeForeignCredit400 = 600000 ∧
    ordinary (.living .mfs) (4*119550+1) - ordinary (.living .mfs) (4*119550) = 28 := by decide +kernel

end TaxLaw.CheckFederalMinimumRates
