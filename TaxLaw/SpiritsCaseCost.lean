import TaxLaw.ProjectCreditTerms
import TaxLaw.BeverageLiability

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure BottledLot where
  volumeMilliliters : Nat
  proofTenths : Nat
  usBottled : Bool
  directlyPurchasedInYear : Bool
  storedByOrForState : Bool
  unconditionalSale : Bool
  deriving Repr, ToJson, FromJson

structure SpiritsYear where
  wholesalerPermit : Bool
  stateAgencyOrSubdivision : Bool
  liable5005 : Bool
  distinct2025BottledLotsAndTitleConfirmed : Bool
  lots : List BottledLot
  deriving Repr, ToJson, FromJson

def privateWholesaler (x : SpiritsYear) := x.wholesalerPermit && !x.stateAgencyOrSubdivision
def beverageKnown (x : SpiritsYear) :=
  x.distinct2025BottledLotsAndTitleConfirmed && x.lots.all (fun v => 0 < v.proofTenths && v.proofTenths ≤ 2000)
def bottlerLots (x : SpiritsYear) := x.lots.filter (fun l => l.usBottled && l.directlyPurchasedInYear)
def warehouseLots (x : SpiritsYear) := x.lots.filter (fun l => l.storedByOrForState && !l.unconditionalSale)
def spiritVolumes (s : List BottledLot) := (s.map (fun l => l.volumeMilliliters*l.proofTenths)).sum
def caseUnit := 9000*800
def spiritsNumerator (x : SpiritsYear) :=
  DrinkTaxes.financeCost (privateWholesaler x) x.liable5005 (spiritVolumes (bottlerLots x))
    (spiritVolumes (warehouseLots x))
def spiritsCredit (x : SpiritsYear) :=
  if beverageKnown x then DRD.ratio 1 (100000*caseUnit) (spiritsNumerator x) else 0

/-- 2024 corporate overpayment rate is 7% each quarter. This checks
    the published Form 8906 factor independently to five decimals. -/
def financing60Days :=
  DRD.ratio (36507^60 - 36500^60) (36500^60) 2568000

theorem compounded_spirit_rate : financing60Days = 29717 := by decide +kernel

def stateInventory (sold : Bool) : SpiritsYear :=
  ⟨false,false,true,true,[⟨4500000,1500,false,false,true,sold⟩]⟩
theorem spirit_proof_and_title :
    spiritsCredit (stateInventory false) = 279 ∧ spiritsCredit (stateInventory true) = 0 ∧
    spiritsCredit {(stateInventory false) with wholesalerPermit := true} = 0 := by decide +kernel

def spiritsRows (x : SpiritsYear) : CreditRows :=
  let k := beverageKnown x
  let a := k && privateWholesaler x
  let b := k && !privateWholesaler x && x.liable5005
  let direct := bottlerLots x
  let stored := warehouseLots x
  let n := if a then spiritVolumes direct else if b then spiritVolumes stored else 0
  [[money k (spiritsCredit x),requireReview (!k) "Verify annual volumes, stated proof, purchases, custody, title and permit."],
   [countWhen (a || b) (n/caseUnit)],
   [countWhen a (spiritVolumes direct/caseUnit)],
   [countWhen a (x.lots.filter (·.usBottled)).length],
   [countWhen a direct.length],
   [countWhen b (spiritVolumes stored/caseUnit)],
   [fractional k 29717 100000,note k "Use the completed 2024 calendar year."],
   [clause x.wholesalerPermit x.stateAgencyOrSubdivision (.instruction "Eligible private wholesaler.")],
   [countWhen k 60],
   [rateWhen k 700],
   [clause k False (.cents 2568)],
   [note k "Form 8906 measures 80-proof case equivalents."],
   [countWhen k 12,countWhen k 750],
   [countWhen k n,countWhen k caseUnit,note k "Divide proof-adjusted volume by the case unit before rounding dollars."]]

inductive SpiritsCreditIssue where
  | caseCost (facts : SpiritsYear)
  deriving Repr, ToJson, FromJson

def distilledPlan : SpiritsCreditIssue → Plan CreditEffect
  | .caseCost x => ⟨"US:5011",spiritsRows x⟩
abbrev bottledCreditRule := readPlan distilledPlan
theorem bottledCredit_cases (k : String) (x : SpiritsCreditIssue) (v : Judgments CreditEffect) :
    resolve (bottledCreditRule k) x = some v ↔ permits (bottledCreditRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
