import TaxLaw.CapitalLossParts
namespace TaxLaw.CarryLaw
open Lean
open Loss
/-- US §172(a),(b)(2),(d)(6),(f). The second base includes older
    losses but neither the vintage being tested nor later losses.
    Both must already reflect other limits, including §§381 and 382.
    For a REIT the first column here retains dividends paid. -/
inductive Regime where
 | usual | reit | nonLife | life
 deriving Repr,ToJson,FromJson,DecidableEq
structure Bases where
 year : Nat
 category : Regime
 taxableBefore172And199AAnd250 : Int
 reitDividendsPaid : Nat
 modifiedForThisVintage : Int
 before2018Available : Nat
 since2018Available : Nat
 otherYearLawAndAcquisitionLimitsChecked : Bool
 deriving ToJson,FromJson,Repr
structure Limits where
 claim : Nat
 modifiedIncomeForUse : Nat
 deriving DecidableEq,ToJson,Repr

def forVintage (x : Bases) :=
 let amt:=x.taxableBefore172And199AAnd250
 (deductionBase (x.category==.reit) amt amt x.reitDividendsPaid).toNat
def deduct (x : Bases) : Option Limits :=
 if x.year<2018 || !x.otherYearLawAndAcquisitionLimitsChecked then none else
 let base:=forVintage x
 let nonLife:=x.category==.nonLife
 some ⟨deductibleUS x.year nonLife base x.before2018Available x.since2018Available,
       statutoryAbsorption nonLife x.year x.modifiedForThisVintage base x.before2018Available⟩
def SeparateLimits (x : Bases) (v : Limits) :=
 let old:=x.before2018Available
 let rem:=forVintage x-old
 let part:=Corp.eighty rem
 let recent:=x.since2018Available
 x.otherYearLawAndAcquisitionLimitsChecked ∧ 2018≤x.year ∧
 ((x.year≤2020 ∨ x.category=.nonLife) → v.claim=old+recent ∧
      v.modifiedIncomeForUse=x.modifiedForThisVintage.toNat) ∧
 (2021≤x.year → x.category≠.nonLife → v.claim=old+min recent part ∧
      v.modifiedIncomeForUse=x.modifiedForThisVintage.toNat-(rem-part))
theorem claim_and_capacity (x : Bases) (v : Limits) :
 deduct x=some v ↔ SeparateLimits x v := by
 cases v
 simp only [deduct,SeparateLimits,deductibleUS,statutoryAbsorption,absorbedUS]
 grind
theorem dividends_only_reit (x : Bases) :
 (x.category=.reit → forVintage x=(x.taxableBefore172And199AAnd250+x.reitDividendsPaid).toNat) ∧
 (x.category≠.reit → forVintage x=x.taxableBefore172And199AAnd250.toNat) := by
 unfold forVintage deductionBase;grind
def usualLimits : Bases := ⟨2025,.usual,100000,15000,87000,16000,125000,true⟩

-- Exact per-return fields, adjusted for applicable law of that year.
structure Preparation where
 figures : Loss.Origin
 personalOrInLieuDeducted : Nat
 deduction199AOr250Included : Nat
 deriving Repr,FromJson,ToJson
def formLoss (x : Preparation) :=
 make {x.figures with startBeforeFloor := x.figures.startBeforeFloor +
               x.personalOrInLieuDeducted + x.deduction199AOr250Included}
def NOLForm (x : Preparation) (amount : Formation) :=
 let a:=x.figures
 let n:=a.nonbusinessOrdinary+(a.nonbusinessCapitalGainBefore1202-a.nonbusinessCapitalLoss)
 let unoffset:= (a.nonbusinessCapitalLoss-a.nonbusinessCapitalGainBefore1202)+
  (a.businessCapitalLoss-(a.businessCapitalGain+(n-a.nonbusinessExpenses)))
 let notExcluded:=a.scheduleDNetLoss-a.excluded1202
 amount.disallowedCapital=(a.capitalLossOnReturn-notExcluded)+(unoffset-(notExcluded-a.capitalLossOnReturn)) ∧
 amount.excessNonbusinessExpenses=a.nonbusinessExpenses-n ∧
 amount.oldDeductionsReversed=a.previousNOLAndDisasterUsed ∧
 amount.gainExclusionReversed=a.excluded1202 ∧
 amount.ordinaryNOL=(-(a.startBeforeFloor+x.personalOrInLieuDeducted+x.deduction199AOr250Included)-
                   amount.excessNonbusinessExpenses-amount.disallowedCapital-
                   a.excluded1202-a.previousNOLAndDisasterUsed).toNat
theorem original_loss (x : Preparation) (v : Formation) :
 some (formLoss x)=some v ↔ NOLForm x v := by
 cases v
 simp only [formLoss,make,NOLForm,Option.some.injEq,Formation.mk.injEq]
 grind only

inductive TaxItem where
 | sold (businessUse depreciable167 realProperty otherwiseBusiness : Bool)
 | casualtyOrTheft165c2or3 | selfEmployed404 | other (attributable : Bool)
 deriving Repr,FromJson,ToJson,DecidableEq
def operating : TaxItem → Bool
 | .sold a b c d => d || (a && (b || c))
 | .casualtyOrTheft165c2or3=>true
 | .selfEmployed404=>false
 | .other b=>b
def Counts : TaxItem → Prop
 | .sold a b c d => d ∨ (a ∧ (b ∨ c))
 | .casualtyOrTheft165c2or3=>True
 | .selfEmployed404=>False
 | .other b=>b
theorem deemed_trade (x : TaxItem) (v : Bool) :
 some (operating x)=some v ↔ (v=true ↔ Counts x) := by
 cases x <;> simp [operating,Counts] <;>grind

structure EntityOrigin where
 incomeLessExpensesBefore172And199AAnd250 : Int
 section243and245AlreadyDeducted : Nat
 section243and245Without246bLimit : Nat
 reit857b2AdjustmentNotIncludingDividendsPaid : Option Int
 deriving Repr,ToJson,FromJson
def corporateOrigin (x : EntityOrigin) :=
 let net:=x.incomeLessExpensesBefore172And199AAnd250+x.section243and245AlreadyDeducted-
     x.section243and245Without246bLimit+(x.reit857b2AdjustmentNotIncludingDividendsPaid.getD 0)
 (-net).toNat
theorem origin_ignores_drd_ceiling (x : EntityOrigin) (d : Nat) :
 some (corporateOrigin x)=some d ↔
 (d:Int)=max 0 (x.section243and245Without246bLimit-(x.section243and245AlreadyDeducted:Int)-
   x.incomeLessExpensesBefore172And199AAnd250-(x.reit857b2AdjustmentNotIncludingDividendsPaid.getD 0)) := by
 simp only [corporateOrigin,Option.some.injEq];omega
end TaxLaw.CarryLaw
