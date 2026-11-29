import TaxLaw.CropPools
namespace TaxLaw.Growers
open Lean
-- §1.199A-8(b)(6),(c)(4),(d)(7), for a separate cooperative
-- outside an EAG. No §172 NOL can be created or increased by a
-- *retained* deduction. Passing through offsets the §1382 deduction.
structure Balance where
  productionIncome : Nat
  preDistributionIncome : Int
  usedLoss : Nat
  authorized : Nat
  passedToPatrons : Nat
  leftUnder1382 : Nat
  takenUnder199Ag : Nat
  unused : Nat
  afterBoth : Int
  deriving DecidableEq, Repr, ToJson

def account (s : Seller) (k : Bool) (u : Pool) (awards : Nat) :=
  let a := allowable s k u
  let m := income k u
  let passed := if u.patronage then min a (min u.otherwise1382 awards) else 0
  let retained := min (a-passed) (m.toNat-u.otherwise1382)
  let taken := passed+retained
  let distribution := u.otherwise1382-passed
  Balance.mk (productionNet u) m (lossUsed k u) a passed distribution taken (a-taken)
    (m-distribution-taken)

theorem absorption (s : Seller) (k : Bool) (u : Pool) (paid : Nat) :
    let b := account s k u paid
    b.takenUnder199Ag + b.unused = b.authorized ∧
    b.leftUnder1382 + b.passedToPatrons = u.otherwise1382 ∧
    b.afterBoth + u.otherwise1382 + (b.takenUnder199Ag-b.passedToPatrons : Nat) = income k u ∧
    (-b.afterBoth).toNat = ((u.otherwise1382 : Int) - income k u).toNat ∧
    b.passedToPatrons ≤ b.takenUnder199Ag ∧
    (u.patronage = false → b.passedToPatrons = 0) := by
  simp only [account]; split <;> grind

structure Exchange where
  cooperative : Seller
  unrelatedBusiness511 : Bool
  source : Pool
  timelyAwardSum : Nat
  isolatedSourceCentsActualAmountsAndRecipientsConfirmed : Bool
  deriving Repr, FromJson, ToJson

def distribute (x : Exchange) : Except String Balance :=
  let b := account x.cooperative x.unrelatedBusiness511 x.source x.timelyAwardSum
  if !x.isolatedSourceCentsActualAmountsAndRecipientsConfirmed || !specified x.cooperative ||
     b.passedToPatrons != x.timelyAwardSum then
    .error "Check cooperative, wage allocation, source amounts in cents and all timely notices. Do not overallocate or pass nonpatronage DPAD."
  else .ok b

theorem sum_is_covered (x : Exchange) (b : Balance) (ok : distribute x = .ok b) :
    b.passedToPatrons = x.timelyAwardSum ∧ x.timelyAwardSum ≤ b.authorized ∧
      (0 < x.timelyAwardSum → x.source.patronage) := by
  have h := absorption x.cooperative x.unrelatedBusiness511 x.source x.timelyAwardSum
  unfold distribute at ok
  grind

def market : Seller := ⟨false,true,false,false,false,false,true⟩

-- 26 CFR §1.199A-8(e), examples 5-7, all inputs here in cents.
def losses (give : Bool) : Exchange :=
  ⟨market,false,⟨true,20000,0,10000,10000,0,9100,50000,[⟨5000,true,true,0⟩],0⟩,
    if give then 819 else 0,true⟩

theorem example_five :
    (distribute (losses true)).toOption = some ⟨10000,9100,900,819,819,8281,819,0,0⟩ ∧
    (distribute (losses false)).toOption = some ⟨10000,9100,900,819,0,9100,0,819,0⟩ := by decide +kernel

-- Receipts from all the patron corn. No §1382(b) distributions in COGS.
def corn (labor distribution award : Nat) : Exchange :=
  let t : Sale := ⟨150000000,true,false,true,.saleExchangeOther,false,false,
    ⟨false,0,0⟩,true,⟨true,0,0⟩⟩
  let sales := gross market t
  let pay := 100*labor
  ⟨market,false,⟨true,sales,0,pay,(sales:Int)-pay,0,distribution*100,0,
    [⟨pay,true,true,0⟩],0⟩,award*100,true⟩

theorem corrected_wages :
    (distribute (corn 200000 1300000 117000)).toOption = none ∧
    (distribute (corn 200000 1300000 100000)).toOption.map Balance.authorized = some 10000000 ∧
    (distribute (corn 300000 1200000 108000)).toOption =
      some ⟨120000000,120000000,0,10800000,10800000,109200000,10800000,0,0⟩ := by decide +kernel
end TaxLaw.Growers
