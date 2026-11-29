import TaxLaw.UnenforceableDeduction
namespace TaxLaw.ReplacementLaw
open Lean
open Payout (Shareholder Assets)
structure DividendEarnings where
 onStockSection317aDistributionNoOverride : Bool
 valueAtDistribution : Payout.Assets
 basis : Nat
 dividend316 : Nat
 pre1913Value : Nat
 deriving ToJson,FromJson,Repr
def breakdown (p : DividendEarnings) :=
 if p.onStockSection317aDistributionNoOverride then
   some (Payout.distribution p.valueAtDistribution p.basis p.dividend316 p.pre1913Value) else none
def Distribution (p : DividendEarnings) (v : Shareholder) :=
 let z:=p.valueAtDistribution
 let n:=z.cash+z.distributedFMV+z.corporateNoteFMV-(z.liabilityOnOtherProperty+z.otherLiabilityAssumed)
 p.onStockSection317aDistributionNoOverride ∧ v.dividend=min p.dividend316 n ∧
 v.basisRecovered=min (n-v.dividend) p.basis ∧ v.basisRecovered+v.remainingBasis=p.basis ∧
 v.dividend+v.basisRecovered+v.before1913Excluded+v.taxableGain=n ∧
 v.taxableGain=n-p.dividend316-p.basis-p.pre1913Value ∧
 v.receivedAssetBasis=z.distributedFMV ∧ v.receivedNoteBasis=z.corporateNoteFMV
theorem after_liabilities (p : DividendEarnings) (v : Shareholder) :
 breakdown p=some v ↔ Distribution p v := by
 have k : p.valueAtDistribution.cash+p.valueAtDistribution.distributedFMV+p.valueAtDistribution.corporateNoteFMV-
       (p.valueAtDistribution.liabilityOnOtherProperty+p.valueAtDistribution.otherLiabilityAssumed)=
       Payout.amount p.valueAtDistribution:=by unfold Payout.amount;omega
 cases v
 simp [breakdown,Distribution,k,Payout.distribution]
 grind
def regulated20 (ca : Bool) (q : (DRD.Stake × Bool) × Bool) :=
 (check20 ca q.1).map (fun active=> if active && !q.2 then
   some (["312(k)","312(n)"],"312(n)(7)") else none)
theorem disregard_but_keep (ca : Bool) (q : (DRD.Stake × Bool) × Bool) (v : Option (List String × String)) :
 regulated20 ca q=some v ↔ DRD.validStake q.1.1 ∧
 (v.isSome ↔ ¬q.2 ∧ ¬ca ∧ q.1.2 ∧ (q.1.1.voteBP≥2000 ∨ q.1.1.valueBP≥2000)) ∧
 (v.isSome → v=some (["312(k)","312(n)"],"312(n)(7)")) := by
 cases v <;>simp [regulated20,check20,Payout.epSpecial] <;>grind
inductive DividendType where
 | redemption | completeLiquidation | organizationOrReorganization | individualDividendRates
 deriving DecidableEq,Repr,ToJson,FromJson
def nearby : DividendType → String
 | .redemption=>"302" | .completeLiquidation=>"331 ff." | .organizationOrReorganization=>"351 ff." | .individualDividendRates=>"1(h)(11)"
theorem special_distribution (d : DividendType) (v : String) :
 some (nearby d)=some v ↔ ((d=.redemption ∧ v="302") ∨ (d=.completeLiquidation ∧ v="331 ff.") ∨
   (d=.organizationOrReorganization ∧ v="351 ff.") ∨ (d=.individualDividendRates ∧ v="1(h)(11)")):=by
 cases d <;>simp [nearby] <;>grind
def stateReferences (q : String) : Option (String × Bool) :=
 if q=="301" then some ("24451-24454",true)
 else if q=="301(b)(2)" then some ("24452(b)",false)
 else if q=="301(c)(2)" then some ("24453(b)",false)
 else none
/-- The 2025 RTC §§24452 and 24453 do not contain (b). False
    means the explicit target is unavailable in the current text. -/
theorem current_subdivision_absent (x : String) (v : String × Bool) :
 stateReferences x=some v ↔
 (x="301" ∧ v=("24451-24454",true)) ∨ (x="301(b)(2)" ∧ v=("24452(b)",false)) ∨
 (x="301(c)(2)" ∧ v=("24453(b)",false)) := by simp [stateReferences];grind
def cashOnly (basis : Nat) : DividendEarnings := ⟨true,⟨100000,0,0,0,0,0,0⟩,basis,100000,0⟩
end TaxLaw.ReplacementLaw
