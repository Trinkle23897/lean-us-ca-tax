import TaxLaw.PartnerTreatment
import TaxLaw.ResidencyFlow

namespace TaxLaw.FirmPartner
open Lean SourceReading
open TaxCode.Individual (Household)

structure Business where
  /-- Distribution of ordinary profit after all partnership expenses,
      including service payments. Same taxable profit in both books. -/
  afterExpenses : Nat
  ratable : Assignment
  guaranteedForServices : Nat
  resident : Bool
  apportionedBP : Nat
  wages : Nat
  wagesInCalifornia : Nat
  grossReceiptsForScheduleP : Nat
  /-- General partner, on US SE tax for both items. Single active
      domestic §199A non-SSTB. No wages, UBIA, AMT or other
      differences, all deductible SE tax attributable to that
      business, no separate entity-tax benefit. Schedule P gross receipts and matched CA apportionment. -/
  allocationAndOneTradeConfirmed : Bool
  deriving Repr, ToJson, FromJson

def distributive (x : Business) := (allocated x.ratable x.afterExpenses).toNat
def statewide (x : Business) := if x.resident then 10000 else x.apportionedBP
def sourced (x : Business) (v : Nat) := DRD.ratio (statewide x) 10000 v
def localGuaranteed : Article "CA:17854" := ⟨direct
  (fun x : Business => !x.resident && x.apportionedBP ≤ 10000)
  (fun x => sourced x x.guaranteedForServices)⟩

theorem no_source (x : Business) (out : x.resident = false) (p : x.apportionedBP = 0) :
    sourced x x.guaranteedForServices = 0 := by simp [sourced,statewide,p,out,DRD.ratio]

theorem default_share (x : Assignment) (invalid : x.substantialEconomicEffect = false) :
    portion x = x.interestBP := by simp [portion,invalid]

structure Both where
  profitInK1 : Nat
  incomeWithGuaranteed : Nat
  californiaProfit : Nat
  californiaGuaranteed : Nat
  halfSEDeductible : Nat
  sourcedHalfSE : Nat
  qualifyingBusiness : Int
  owner : Personal.Output
  deriving Repr, ToJson

def profit (x : Business) : Except String Both := do
  if !x.allocationAndOneTradeConfirmed || x.ratable.interestBP == 0 || x.ratable.interestBP > 10000 ||
      x.ratable.agreedBP.any (· > 10000) || x.apportionedBP > 10000 ||
      x.wages < 60000 || x.wages < x.wagesInCalifornia then
    throw "Confirm partners, taxable share, actual guaranteed payment, foreign and other distributions and SE/QBI allocation"
  let ordinary := distributive x
  let full := ordinary+x.guaranteedForServices
  let h := {California.Examples.worker with wages := x.wages, seIncome := full}
  let adj := (TaxCode.Individual.A.halfSeTax h).toNat
  let business := (ordinary:Int)-adj
  let q := QBI.ordinary 1 business 0
  let q := {q with income := q.income ++ [⟨.guaranteedServices,true,true,x.guaranteedForServices⟩]}
  let guar := sourced x x.guaranteedForServices
  let ord := sourced x ordinary
  let total := ord+guar
  let cost := DRD.ratio total full adj
  if x.grossReceiptsForScheduleP < full then throw "Review aggregate receipts for Schedule P"
  let world : California.BusinessAMT := ⟨x.grossReceiptsForScheduleP,(full:Int)-adj,0⟩
  let share := California.businessAMT {world with taxableBusinessIncome := (total:Int)-cost}
  let here := if x.resident then California.Residence.resident
    else .nonresident ⟨(x.wagesInCalifornia:Int)+total-cost,share⟩
  let initial := ResidencyFlow.blank h here
  let c := initial.base.california
  let state := {c with preferences := {c.preferences with business := some world}}
  let ret := {initial with base := {initial.base with california := state}}
  let r ← Personal.calculate {ret with businessDeduction? := some {QBI.empty with columns := [QBI.asColumn q]}}
  return ⟨ordinary,full,ord,guar,adj,cost,business,r⟩

def businessCase (guar : Nat) (resident := false) (economic := false) : Business :=
  ⟨5*(90000-guar),⟨2000,some 2500,economic⟩,guar,resident,4000,80000,0,1200000,true⟩

end TaxLaw.FirmPartner
