import TaxLaw.PurchaseReturn
namespace TaxLaw.EmployeeStock
open Lean

structure Mixed where
  personalWithoutExercise : Personal.Input
  fullTranche : ISO.Exercise
  identifiedISOSold : Nat
  identifiedNSOSold : Nat
  daySold : California.Date
  samePriceDollars : Nat
  grantOrderAndBasisVerifiedNoValuationAtGrant : Bool
  deriving Repr, ToJson, FromJson
structure Executed where
  incentiveShares : Nat
  ordinaryOptionShares : Nat
  ordinaryExerciseWages : Nat
  isoDispositionWages : Nat
  saleShortTermGain : Int
  amtAdditionOnHeldShares : Nat
  endingRegularBasis : Nat
  endingAMTBasis : Nat
  owner : Personal.Output
  deriving Repr, ToJson
def incentiveShares (q : ISO.Exercise) :=
  ISO.sharesWithinLimit q.grant.priorFirstExercisableValue q.grant.grantFMV q.firstExercisableShares

def ordinaryGain (shares strike spread price : Nat) : Int :=
  (shares:Int)*((price:Int)-strike-spread)

theorem split_tranche (x : ISO.Exercise) :
    incentiveShares x + (x.firstExercisableShares-incentiveShares x) = x.firstExercisableShares ∧
    incentiveShares x * x.grant.grantFMV ≤ ISO.room x.grant.priorFirstExercisableValue := by
  unfold incentiveShares ISO.sharesWithinLimit
  split
  · simp_all
  · constructor
    · omega
    · apply (Nat.le_div_iff_mul_le (by omega)).mp
      exact Nat.min_le_right ..

-- A full, fully vested exercise; per-share dollar values are integral.
-- Shares sold are expressly identified from issuer records. FICA applies
-- to ordinary exercise compensation. No other grant defects are allowed.
def divided (m : Mixed) : Except String Executed := do
  let q := m.personalWithoutExercise
  let x := m.fullTranche
  let iso := incentiveShares x
  let nso := x.firstExercisableShares-iso
  let some pay := q.wageBases | throw "Supply both original W-2 wage bases."
  if !m.grantOrderAndBasisVerifiedNoValuationAtGrant || x.shares != x.firstExercisableShares ||
    x.optionCostPerShare != 0 || x.exercised.year != 2025 || x.grant.firstExercisable.year != 2025 ||
    x.rightsFree.map ISO.Vest.day != some x.exercised || x.sales2025.length > 0 ||
    x.shares == 0 || x.grant.grantFMV == 0 || x.filed83b.isSome ||
    m.identifiedISOSold > iso || m.identifiedNSOSold > nso ||
    !m.daySold.valid2025 || m.daySold.stamp < x.exercised.stamp ||
    q.option.isSome || q.optionSource.isSome || q.investment.isSome || q.base.california.residence.source?.isSome then
    throw "Use fully vested entire 2025 tranche, certified split and specifically identified sale, one head employer, both W-2 boxes and full-year California residence."
  -- Also test the non-dollar eligibility conditions if the entire option overflowed.
  let test := {x with shares := 1, firstExercisableShares := 1,
                      grant := {x.grant with priorFirstExercisableValue := 0}}
  if x.grant.grantFMV > 100000 then throw "Split of high-value shares requires review."
  let _ ← ISO.calculate test
  let sold := m.identifiedISOSold
  let sales := if sold == 0 then [] else [ISO.Sale.mk m.daySold sold (sold*m.samePriceDollars)]
  let plan := if iso == 0 then none else some {x with firstExercisableShares := iso, shares := iso,sales2025 := sales}
  let i ← (plan.mapM ISO.calculate)
  let e := i.getD {}
  let strike := x.grant.strike
  let spread := x.valueAtExercise - strike
  let w := nso*spread
  let g := ordinaryGain m.identifiedNSOSold strike spread m.samePriceDollars
  let h := q.base.household
  let changed := {h with wages := h.wages + w, shortTermGains := h.shortTermGains+g}
  let base := {q.base with household := changed}
  let payroll := {pay with first := ⟨min 176100 (pay.first.oasdi+w),pay.first.medicare+w⟩}
  let r ← Personal.calculate {q with base := base, option := plan, wageBases := some payroll}
  let kept := (nso-m.identifiedNSOSold)*(strike+spread)
  return ⟨iso,nso,w,(e.sales.map ISO.Disposed.wages).sum,g+(e.sales.map ISO.Disposed.gain).sum,
          e.exerciseAddition,e.heldRegularBasis+kept,e.heldAMTBasis+kept,r⟩
def joined (earlier isoSold ordinarySold : Nat) : Mixed :=
  let x := Cases.exercise 2025 100 400 1000
  let o := {x.grant with priorFirstExercisableValue := earlier,firstExercisable := ⟨2025,1,3⟩}
  let p := {Cases.baseline with wageBases := some ⟨⟨100000,100000⟩,⟨0,0⟩⟩}
  ⟨p,{x with grant := o},isoSold,ordinarySold,⟨2025,11,12⟩,230,true⟩
end TaxLaw.EmployeeStock
