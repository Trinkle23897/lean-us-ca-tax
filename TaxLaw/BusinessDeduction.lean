import TaxLaw.Households
import TaxLaw.SourceReading

namespace TaxLaw.QBI
open TaxCode.Individual SourceReading

/-- The state calculation starts from federal AGI. Once either
    computation of §199A is admitted, *the whole state line* is
    independent of columns and of which federal deduction wins. -/
def withBook (x : Personal.Input) (b : Option Account) := {x with businessDeduction? := b}

theorem still_california (x : Personal.Input) (p : Personal.Prepared)
    (first second : Option Account) (i j : Bool) :
    (Personal.finish (withBook x first) p (Personal.federal (withBook x first) p i)).california =
    (Personal.finish (withBook x second) p (Personal.federal (withBook x second) p j)).california := by
  rfl

structure ReturnFacts where
  filing : Filing
  taxableBefore : Nat
  netCapitalDividends : Nat
  data : Account
  corporation : Bool

def underSectionA (p : ReturnFacts) :=
  (worksheet p.filing p.taxableBefore p.netCapitalDividends p.data).underA

def underA (p : ReturnFacts) := if p.corporation then 0 else underSectionA p

def federal : Article "US:199A" :=
  ⟨checked (fun p => valid p.data) ReturnFacts.corporation underSectionA (fun _ => 0) underA
   (fun _ _ => rfl)⟩

/-- §199A(g). Inputs are the allowable, allocable amounts under
    (g)(3),(5). Compute each required separate pool (including
    patronage / nonpatronage) on its own. -/
structure Producer where
  subchapterT : Bool
  producesOrMarketsAgriculturalOrHorticultural : Bool
  eligibleDomesticProductionReceipts : Nat
  costOfGoodsAndOtherAllocatedExpenses : Nat
  incomeBefore1382bc : Int
  allocableW2 : Nat
  oilProductionIncome : Nat

def production (q : Producer) :=
  if !q.subchapterT || !q.producesOrMarketsAgriculturalOrHorticultural then 0 else
  let basis := min (q.eligibleDomesticProductionReceipts-q.costOfGoodsAndOtherAllocatedExpenses)
       q.incomeBefore1382bc.toNat
  reduction basis q.allocableW2 - ((min basis q.oilProductionIncome*3+50)/100)

def passToPatron (q : Producer) (eligible writtenWithin1382d : Bool)
    (forQualifiedPayments notified : Nat) :=
  if eligible && writtenWithin1382d then min (production q) (min forQualifiedPayments notified) else 0

theorem producer_ceiling (p : Producer) (b timely : Bool) (qualified award : Nat) :
    passToPatron p b timely qualified award ≤ (p.allocableW2+1)/2 ∧
    passToPatron p b false qualified award = 0 := by
  simp [passToPatron,production,reduction]; grind

def empty : Account := ⟨[],0,[],[],0,0,true⟩
def ordinary (k : Nat) (net : Int) (pay : Nat) : Unit :=
  ⟨k,false,false,true,.other,1200000,0,false,[⟨.ordinary,true,true,net⟩],pay,0,[]⟩
def asColumn (u : Unit) : Block := ⟨[u],none,0,0⟩
def items (group : Bool) : Account :=
  let prop : Asset := ⟨200000,true,true,true,⟨2019,2,10⟩,2024,false,100,false⟩
  let a := {ordinary 1 80000 0 with assets := [prop]}
  let b := ordinary 2 (-30000) 60000
  let together : Together := ⟨5000,true,true,true,false,true,true⟩
  let g := if group then [Block.mk [a,b] (some together) 0 0] else [asColumn a,asColumn b]
  {empty with columns := g}

def fromLedger (pay : Nat) (trade : Int) (dividends : Nat) (book : Account) : Personal.Input :=
  {base := {California.Examples.owner with
      household := {California.Examples.worker with
        wages := pay,otherIncome := trade,ordinaryDividends := dividends}},
   businessDeduction? := some book}

def grouped (yes : Bool) := fromLedger 250000 50000 0 (items yes)
def reitExample (days : Nat) :=
  let ptpLoss : PublicPartnership := ⟨true,false,[⟨.ordinary,true,true,-400⟩],0⟩
  let portfolio := {empty with
    realty := [⟨3300,days,false,false⟩], partnerships := [ptpLoss],reitPTPCarry := 900,
    lossCarry := 5000}
  {fromLedger 100000 (-400) 3300 portfolio with otherInvestmentNet := -400}

def serviceExample (professional : Bool) :=
  let line := {ordinary 1 80000 4000 with
    field := if professional then .consulting else .architecture,
    incidentToService := if professional then 1200000 else 0}
  fromLedger 158050 80000 0 {empty with columns := [asColumn line]}

theorem aggregation_changes :
    (worksheet .single 284250 0 (items false)).total = 5000 ∧
      (worksheet .single 284250 0 (items true)).total = 10000 := by decide +kernel

end TaxLaw.QBI
