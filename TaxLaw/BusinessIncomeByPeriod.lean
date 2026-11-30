import TaxLaw.BusinessDeductionsOnBothReturns
import TaxLaw.PriorityWorksheet
import TaxLaw.NetLossApplications

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Priority (Period)

structure AnnualBusiness where
  year : Period
  facts : QBI.ReturnFacts
  -- For 2026 include every participating activity, including net losses.
  -- A missing record is unresolved until the completeness flag is set.
  participation : List (Nat × Passive.Work) := []
  participationComplete : Bool := false
  deriving Repr, ToJson, FromJson

namespace AnnualBusiness
def units (s : AnnualBusiness) := s.facts.data.columns.flatMap QBI.Block.businesses

def adjustedItem (s : AnnualBusiness) (x : QBI.Amount) :=
  if s.year== .y26 && x.kind== .previousLoss 2025 then {x with kind:= .ordinary} else x

def net (s : AnnualBusiness) (u : QBI.Unit) :=
  ((u.income.map s.adjustedItem).map QBI.includeAmount).sum

def alive (s : AnnualBusiness) (p : QBI.Asset) :=
  let y := s.year.year
  p.placed.valid && p.placed.year≤y &&
    (y*10000+1231≤(ISO.afterMonths p.placed 120).stamp || y≤p.lastFull168YearExcludingADS)

def basis (s : AnnualBusiness) (p : QBI.Asset) :=
  if p.tangibleDepreciable && p.availableHeldAtClose && p.businessUseThisYear &&
    s.alive p && !QBI.rapid p then p.unadjustedBasis else 0

def confirmed (s : AnnualBusiness) :=
  let a := s.facts.data
  let withoutDates := {a with columns:=a.columns.map fun g =>
      {g with businesses:=g.businesses.map fun u => {u with assets:=[]}}}
  let records := s.participation.map Prod.fst
  let keys := s.units.map (·.key)
  QBI.valid withoutDates && records.eraseDups.length==records.length &&
    s.participation.all (fun ⟨key,w⟩ => keys.contains key &&
      w.managementMinutes≤Passive.combined w && w.minutes≤365*1440 && w.spouse≤365*1440 &&
      w.priorIndependentlyMaterialYears.all (fun y => y>0 && y<s.year.year)) &&
    (s.units.flatMap (·.assets)).all (fun p =>
      p.placed.valid && p.placed.year≤s.year.year && p.daysUsed≤365)

def includeService (s : AnnualBusiness) :=
  Priority.parts s.year s.facts.filing s.facts.taxableBefore

def earnings (s : AnnualBusiness) (g : QBI.Block) : QBI.Totals :=
  let good := g.businesses.filter (!QBI.rejected ·)
  let share := s.includeService (good.any QBI.service)
  let wages := good.map (fun u => QBI.wages true u.daysAfterExtendedDeadline u.properWages)
  let ubia := (good.flatMap QBI.Unit.assets).map s.basis
  ⟨g.businesses.map (·.key),share (good.map s.net).sum,
   (share wages.sum).toNat,(share ubia.sum).toNat,QBI.reduction g.patronIncome g.patronWages⟩

def material (s : AnnualBusiness) (u : QBI.Unit) :=
  !QBI.rejected u && s.participation.any (fun (k,w) => k==u.key && Passive.participatesIn s.year.year w)

def activeQBI (s : AnnualBusiness) : Int :=
  ((s.units.filter s.material).map fun u => s.includeService (QBI.service u) (s.net u)).sum

def publicAmounts (s : AnnualBusiness) : QBI.Public :=
  let p := s.facts.data
  let reit := (p.realty.map QBI.countREIT).sum
  let subtotal := fun (svc : Bool) =>
    ((p.partnerships.filter fun a => a.specifiedServices==svc).map fun a =>
      QBI.ptp {a with items:=a.items.map s.adjustedItem}).sum
  let service := s.includeService true (subtotal true)
  let net := reit+subtotal false+service
  let rem := net-p.reitPTPCarry
  ⟨reit,subtotal false,service,net,QBI.fifth rem.toNat,(-rem).toNat⟩

/-- Reuse the loss allocation and repricing for independent trades,
    extending the 2026 phase-in to aggregation, PTPs and carryovers. -/
def sheet (s : AnnualBusiness) : QBI.Deduction :=
  let p := s.facts
  if s.year== .y25 then ExpenseLaw.electedBook p else
    let columns := p.data.columns.map s.earnings
    let profit := QBI.positive columns
    let losses := QBI.negative columns+p.data.lossCarry
    let matched := min profit losses
    let settings : Priority.Schedule :=
      ⟨s.year,p.filing,p.taxableBefore,p.netCapitalDividends,[],true,true⟩
    let subtotal := (QBI.split p.filing p.taxableBefore profit matched 0 matched columns).map
       (Priority.repriced settings)
    let trade := (subtotal.map (·.eligible)).sum
    let publicRows := s.publicAmounts
    let cap := QBI.fifth (p.taxableBefore-p.netCapitalDividends)
    let amount := Priority.activeDeduction s.year s.activeQBI (min (trade+publicRows.component) cap)
    let cooperative := min p.data.cooperativeDPADNotified (p.taxableBefore-amount)
    ⟨p.taxableBefore,p.netCapitalDividends,subtotal,trade,losses-profit,publicRows,cap,amount,
      cooperative,amount+cooperative⟩

def beforeFloor (s : AnnualBusiness) :=
  min (s.sheet.business+s.sheet.reitAndPTP.component) s.sheet.incomeCap

def allowed (s : AnnualBusiness) (ca : Bool) : Option (Nat × Nat) :=
  if ca || s.facts.corporation then some (0,0)
  else if !s.confirmed || (s.year== .y26 && s.beforeFloor<400 && !s.participationComplete) then none
  else some (s.sheet.underA,s.sheet.cooperativeG)
end AnnualBusiness

def completeAccount (loss : Nat) : AnnualBusiness :=
  let data := {QBI.empty with
    columns:=[QBI.asColumn (QBI.ordinary 1 1700 0),QBI.asColumn (QBI.ordinary 2 (-(loss:Int)) 0)]}
  {year:= .y26,facts:=⟨.single,40000,0,data,false⟩,
   participation:=[(1,Passive.work 30001 0),(2,Passive.work 30001 0)],participationComplete:=true}

theorem signed_minimum_on_both_returns :
    (completeAccount 700).allowed false = some (400,0) ∧
    (completeAccount 701).allowed false = some (200,0) ∧
    (completeAccount 700).allowed true = some (0,0) ∧
    ({completeAccount 700 with participationComplete:=false} : AnnualBusiness).allowed false=none :=
  by decide +kernel

theorem previous_account_preserved (s : AnnualBusiness) (h : s.year= .y25) :
    s.sheet=ExpenseLaw.electedBook s.facts := by simp [AnnualBusiness.sheet,h]

end TaxLaw.IncomeDeductionsLaw
