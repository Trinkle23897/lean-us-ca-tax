import TaxLaw.LossAccount
import TaxLaw.BusinessDeduction

namespace TaxLaw.Loss
open Lean

/-- Standard deductions. US citizen, full-year CA resident, single or
    jointly filing, no dependents. Income is limited to wages from one
    employer and studied non-passive, non-SE ordinary K-1 income.
    Separately reconciled §199A if any. No §250, other AMT, excluded business income,
    separate capital or MTI adjustments. Characteristics/balances,
    including passive and at-risk limitations, are required inputs. -/
structure PersonalYear where
  joint : Bool
  age : Nat
  spouseAge : Option Nat
  wagesOneEarner : Nat
  k1Federal : Int
  k1State : Int
  caAggregateGross : Nat
  previousExcessState : Nat
  federal : List Lot
  alternative : List Lot
  california : List Lot
  stateAMT : List Lot
  businessCharacterThresholdsAndBalancesConfirmed : Bool
  standardAndNoUnreportedItems : Bool
  qbi? : Option QBI.Account := none
  deriving Repr, ToJson, FromJson

def known (x : PersonalYear) :=
  x.businessCharacterThresholdsAndBalancesConfirmed && x.standardAndNoUnreportedItems &&
    25 ≤ x.age && x.age < 65 && x.joint == x.spouseAge.isSome &&
    !x.spouseAge.any (fun n => n < 25 || 65 ≤ n) &&
    x.caAggregateGross ≥ 1000000 && x.caAggregateGross ≥ x.k1State.toNat &&
    validLedger false x.federal && validLedger false x.alternative &&
    validLedger true x.california && validLedger true x.stateAMT

/-- Deduct the US amount on Schedule 1. Reverse that change before
    claiming independent state amounts. Restore each regular NOL
    separately for Form 6251 and Schedule P. -/
def adjustment (us ca : Int) : California.Adjustments :=
  {otherSubtractions := (us-ca).toNat, otherAdditions := (ca-us).toNat}

theorem replaces (us ca : Int) :
    let a := adjustment us ca
    us-a.otherSubtractions+a.otherAdditions = ca := by
  simp only [adjustment]; omega

def simpleReturn (p : PersonalYear) (us ca usAlt caAlt : Int) : Personal.Input :=
  let h := {California.Examples.worker with
    wages := p.wagesOneEarner, head := {age := p.age}, otherIncome := us,
    spouse := p.spouseAge.map (fun a => {age := a}),
    filing := if p.joint then .mfj else .single}
  let state := {California.Examples.resident 0 with
    adjustments := adjustment us ca, preferences := {netNOLDifference := caAlt-ca}}
  { base := {California.Examples.owner with
      household := h, california := state,
      federalItemize := some false, californiaItemize := some false},
    otherFederalAMTI := usAlt-us, businessDeduction? := p.qbi? }

structure Used where
  federal : LedgerResult
  alternative : LedgerResult
  california : LedgerResult
  stateAMT : LedgerResult
  deriving Repr, ToJson, DecidableEq

def lossCharacter (p : QBI.Account) (ordinary : Int) (used : Nat) :=
  let entries := (p.columns.flatMap QBI.Block.businesses).flatMap QBI.Unit.income
  let now := entries.filter (fun x => x.kind == .ordinary)
  let prior := entries.filter (fun x => x.kind == .eblNowDeductible)
  p.realty.isEmpty && p.partnerships.isEmpty && p.cooperativeDPADNotified == 0 &&
    now.length+prior.length == entries.length &&
    (now.map QBI.Amount.value).sum == ordinary &&
    prior.all (fun m => m.value ≤ 0 && m.takenIntoTaxableIncome) &&
    (-(prior.map QBI.Amount.value).sum).toNat ≤ used

def books (x : PersonalYear) (before : Personal.Output) (suspend : Bool) : Used :=
  let us := before.federal
  let ca := before.california
  let fed := regular (us.line.agi-us.line.deduction) x.federal
  -- Compute §199A after the regular NOL, then cap AMT losses.
  -- §172's percentage base excludes §199A, the §56 cap uses AMTI.
  let status := if x.joint then TaxCode.Individual.Filing.mfj else .single
  let deduction := (x.qbi?.map (fun book =>
    (QBI.worksheet status (fed.before-fed.canDeduct).toNat 0 book).total)).getD 0
  let without := us.audit.rawAMTI + us.line.qbiDeduction
  ⟨fed,altUS without (without-deduction) x.alternative,
   residentCA (ca.worldAGI-ca.deduction) false suspend x.california,
   residentCA ca.worldAMTI true suspend x.stateAMT⟩

structure Taxed where
  federalBusiness : BusinessUse
  stateBusiness : BusinessUse
  businessForSuspension : Int
  modifiedAGI : Int
  ordinaryCASuspended : Bool
  operatingLoss : Used
  generatedFederalFor2026 : Nat
  generatedCaliforniaFor2026 : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def individual (x : PersonalYear) : Except String Taxed := do
  if !known x then throw "Review K-1, other income, §199A, AMT exclusion, carry years and filing assumptions"
  let a := resolve false x.joint x.k1Federal 0
  let b := resolve true x.joint x.k1State x.previousExcessState
  let u := a.adjustedIncome
  let c := b.adjustedIncome
  let prior ← Personal.calculate (simpleReturn {x with qbi? := none} u c u c)
  -- FTB 3805V. Modified AGI is Form 540 line 13 WITHOUT federal NOL.
  let gross := prior.federal.line.agi
  let suspend := blocked 2025 false ⟨false,x.k1State,gross,false,false⟩
  let loss := books x prior suspend
  if x.qbi?.any (fun book => !lossCharacter book u loss.federal.canDeduct) then
    throw "Ordinary items and §461(l) amounts must reconcile to K-1 income and the federal NOL"
  let owner ← Personal.calculate (simpleReturn x
    (u-loss.federal.canDeduct) (c-loss.california.canDeduct)
    (u-loss.alternative.canDeduct) (c-loss.stateAMT.canDeduct))
  let f := make (simpleOrigin x.wagesOneEarner u prior.federal.line.deduction.toNat loss.federal.canDeduct)
  let s := make (simpleOrigin x.wagesOneEarner c prior.california.deduction.toNat loss.california.canDeduct)
  return ⟨a,b,x.k1State,gross,suspend,loss,f.ordinaryNOL+a.leavesAsNOL,s.ordinaryNOL,owner⟩

theorem invalid_individual (x : PersonalYear) (bad : known x = false) :
    (individual x).toOption = none := by simp [individual,bad]; rfl

def zero : PersonalYear :=
  ⟨false,42,none,100000,0,0,2000000,0,[],[],[],[],true,true,none⟩
def priorLot (yr n : Nat) (special := false) : Lot :=
  {year := yr,remaining := n,protectedCA := special}

def tests (ca : Int) (alsoBig : Bool) : PersonalYear :=
  let u : Int := if alsoBig then 900000 else 899999
  let fed := [priorLot 2021 150000]
  let cal := [priorLot 2021 150000,priorLot 2023 30000 true]
  {zero with
    k1Federal := u, k1State := ca, federal := fed, alternative := fed,
    california := cal,stateAMT := cal}

def negative (previous : Nat) : PersonalYear :=
  {zero with k1Federal := -500000, k1State := -500000,previousExcessState := previous}

def inLoss (current : Int) : PersonalYear :=
  {zero with k1Federal := current,k1State := current,previousExcessState := 120000}

def aged (year : Nat) : PersonalYear :=
  {zero with federal := [priorLot year 130000], alternative := [priorLot year 130000]}

def pairedDeductions (wasExcess : Bool) : PersonalYear :=
  let y := [priorLot 2023 30000]
  let b := QBI.ordinary 1 45000 0
  let group := if wasExcess then
    {b with income := b.income ++ [⟨.eblNowDeductible,true,true,-30000⟩]} else b
  {zero with
    k1Federal := 45000,k1State := 45000, federal := y, alternative := y,
    california := if wasExcess then [] else y, stateAMT := if wasExcess then [] else y,
    previousExcessState := if wasExcess then 30000 else 0,
    qbi? := some {QBI.empty with columns := [QBI.asColumn group]}}

theorem two_ledgers :
    let f := resolve false false (-500000) 0
    let c := resolve true false (-500000) 0
    let start := fun n => (make (simpleOrigin 100000 n 15750 0)).ordinaryNOL
    start f.adjustedIncome+f.leavesAsNOL = 400000 ∧
      start c.adjustedIncome = 213000 ∧ c.leavesAsExcess = 187000 := by decide +kernel

end TaxLaw.Loss
