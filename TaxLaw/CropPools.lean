import TaxLaw.CropReceipts
namespace TaxLaw.Growers
open Lean
-- Treas. Reg. §§1.199A-8(b),(c) and -9(c)(3). Test at the proper
-- whole cooperative or consolidated-group level. Optional elections
-- to treat all as DPGR or all as other receipts must qualify.
inductive Method where
  | split | allDomestic | noneDomestic
  deriving DecidableEq, Repr, FromJson, ToJson

def deMinimis (yes no : Nat) (method : Method) : Option Nat :=
  match method with
  | .split => some yes
  | .allDomestic => if 10*no < yes+no then some (yes+no) else none
  | .noneDomestic => if 10*yes < yes+no then some 0 else none

theorem tenth (n : Nat) :
    deMinimis (9*n) n .allDomestic = none ∧
    deMinimis (9*n+1) n .allDomestic = some (10*n+1) ∧
    deMinimis n (9*n) .noneDomestic = none := by
  simp [deMinimis]; omega

-- Actual operations only. A payment from another specified cooperative
-- excluded per §1.199A-8(d)(8) must not enter any of these amounts.
-- Sources are ALREADY separated and allocated under §§1.199A-8 to -11.
-- Use a single monetary unit for a pool. Round half up to that unit.
structure Salary where
  amounts6051a3and8 : Nat
  allocableToDPGR : Bool
  properlyReportedToSSA : Bool
  daysAfterExtendedDue : Nat
  deriving Repr, FromJson, ToJson

def payroll (q : Salary) :=
  QBI.wages (q.allocableToDPGR && q.properlyReportedToSSA)
    q.daysAfterExtendedDue q.amounts6051a3and8

theorem wage_source (q : Salary) :
    0 < payroll q ↔ q.allocableToDPGR ∧ q.properlyReportedToSSA ∧
      q.daysAfterExtendedDue ≤ 60 ∧ 0 < q.amounts6051a3and8 := by
  simp [payroll,QBI.wages]; grind

inductive OilActivity where
  | production | refining | processing | transport | distribution | other
  deriving Repr, FromJson, ToJson, DecidableEq

def petroleum (oilGasOrFormer927Primary dpgrIncludingExceptions : Bool) (a : OilActivity) (n : Nat) :=
  if oilGasOrFormer927Primary && dpgrIncludingExceptions && a != .other then n else 0

theorem delivery_class (n : Nat) :
    petroleum true false .transport n = 0 ∧ petroleum true true .transport n = n ∧
    petroleum true true .refining n = n ∧ petroleum false true .distribution n = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

structure Pool where
  patronage : Bool
  domesticReceipts : Nat
  allocatedGoods : Nat
  allocatedOther : Nat
  beforeBothAndNOL : Int
  unrelatedBeforeBothAndNOL : Int
  otherwise1382 : Nat
  allowableNOL : Nat
  salaries : List Salary
  oilQPAI : Nat
  deriving Repr, FromJson, ToJson

-- §511 substitution concerns taxable income, not gross production receipts.
def before (section511 : Bool) (u : Pool) :=
  if section511 then u.unrelatedBeforeBothAndNOL else u.beforeBothAndNOL

def lossUsed (section511 : Bool) (u : Pool) :=
  let room := (before section511 u).toNat
  min u.allowableNOL (if u.patronage then room-u.otherwise1382 else room)

def income (section511 : Bool) (u : Pool) :=
  before section511 u - (lossUsed section511 u : Int)

theorem disregarded (k : Bool) (u : Pool) (pat : u.patronage) :
    before true u = u.unrelatedBeforeBothAndNOL ∧
    min u.otherwise1382 (before k u).toNat ≤ (income k u).toNat ∧
    income k u + lossUsed k u = before k u := by
  refine ⟨rfl,?_,?_⟩ <;> simp only [income,lossUsed,pat,↓reduceIte] <;> omega

def producer (s : Seller) (k : Bool) (u : Pool) : QBI.Producer :=
  ⟨Patron.federal (entity s),s.producesAgriculturalOrHorticultural || s.marketsAgriculturalOrHorticultural,
    u.domesticReceipts,u.allocatedGoods+u.allocatedOther,
    income k u,(u.salaries.map payroll).sum,u.oilQPAI⟩

def allowable (s : Seller) (k : Bool) (u : Pool) :=
  if u.patronage || s.farm521 then QBI.production (producer s k u) else 0
def productionNet (u : Pool) := u.domesticReceipts-(u.allocatedGoods+u.allocatedOther)
def limited (s : Seller) (k : Bool) (u : Pool) :=
  if specified s && (u.patronage || s.farm521) then
    let m := min (productionNet u) (income k u).toNat
    min ((9*m+50)/100) (((u.salaries.map payroll).sum+1)/2) - ((3*min m u.oilQPAI + 50)/100)
  else 0

theorem two_sources (s : Seller) (k : Bool) (u : Pool) :
    allowable s k u = limited s k u ∧
    allowable s k u ≤ ((u.salaries.map payroll).sum+1)/2 ∧
    (u.patronage = false → s.farm521 = false → allowable s k u = 0) := by
  simp only [allowable,limited,specified,productionNet,producer,QBI.production,QBI.reduction]
  simp [Nat.mul_comm]; grind
end TaxLaw.Growers
