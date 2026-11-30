import TaxLaw.ExemptionComponents
import TaxLaw.RetirementContributionLimit

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open RetirementLaw (CoveragePlan SourceOfCash compensation219 active)
open TaxCode.Individual (Filing)
open TaxCode.Individual.A (Coverage iraApplicableAmountIRS iraRangeIRS reducedLimit)
open California (Date)

inductive IRAReceipt where
  | traditionalCash | simplifiedEmployer | simple | rollover | endowment | inherited | trust501c18
  deriving Repr, BEq, ToJson, FromJson

/-- One contributor's deposits or a single §501(c)(18) employee.
    The traditional payment includes any employer payment reported as
    wages. Contributions other than rollovers are assigned to one year. -/
structure Contribution219 where
  year : Nat
  purpose : IRAReceipt := .traditionalCash
  filing : Filing
  livedApartAllYear : Bool := false
  ageAtClose : Nat
  amounts : List (SourceOfCash × Nat)
  spouseCompensation : Nat := 0
  spouseDeductible : Nat := 0
  spouseDesignated : Nat := 0
  spouseRoth : Nat := 0
  covered : List CoveragePlan := []
  spouseCovered : List CoveragePlan := []
  magiAfter86And469 : Int
  paid : Nat
  employerPaidToNonselfEmployee : Nat := 0
  lifeInsurancePart : Nat := 0
  gross415 : Nat := 0
  roth : Nat := 0
  designated : Nat := 0
  prior4973Eligible : Nat := 0
  closedYearOverallowance : Nat := 0
  paidOn : Date
  originalReturnDeadline : Date
  deriving Repr, ToJson, FromJson

namespace Contribution219
def indexed (p : Contribution219) := p.year==2025 || p.year==2026
def onTime (p : Contribution219) :=
  p.paidOn.valid && p.originalReturnDeadline.valid && p.paidOn.year≥p.year &&
    p.paidOn.stamp≤p.originalReturnDeadline.stamp && p.originalReturnDeadline.year==p.year+1

def annual (p : Contribution219) := if p.year==2025 then 7000 else 7500
def catchup (p : Contribution219) := if p.ageAtClose<50 then 0 else if p.year==2025 then 1000 else 1100
def limit (p : Contribution219) := p.annual+p.catchup
def comp (p : Contribution219) := compensation219 p.amounts

def lowerJoint (p : Contribution219) := p.filing== .mfj && p.comp<p.spouseCompensation
def compensationRoom (p : Contribution219) :=
  p.comp+if p.lowerJoint then p.spouseCompensation-(p.spouseDeductible+p.spouseDesignated+p.spouseRoth) else 0

def coverage (p : Contribution219) : Coverage :=
  if active p.covered then .self else if active p.spouseCovered then .spouseOnly else .none

def threshold (p : Contribution219) : Option Int :=
  let value := iraApplicableAmountIRS p.filing p.livedApartAllYear p.coverage
  if p.year==2025 then value else
    value.map fun t => if t=0 then 0 else
      if p.coverage== .spouseOnly then 242000
      else if p.filing== .mfj || p.filing== .qss then 129000 else 81000

def band (p : Contribution219) := iraRangeIRS p.filing p.coverage
def afterCoverage (p : Contribution219) : Nat :=
  match p.threshold with
  | none => p.limit
  | some t => (reducedLimit p.limit (p.magiAfter86And469-t) p.band).toNat

def regular (p : Contribution219) := p.purpose== .traditionalCash || p.purpose== .endowment
def qualified (p : Contribution219) :=
  if !p.regular || !p.onTime then 0
  else p.paid-(if p.purpose== .endowment then p.lifeInsurancePart else 0)

def both (p : Contribution219) := min p.limit p.compensationRoom
def phased (p : Contribution219) := min p.both p.afterCoverage
def carryUsed (p : Contribution219) :=
  if p.regular then min p.prior4973Eligible (min (p.phased-p.qualified) (p.both-p.qualified-p.roth)) else 0

def deduction (p : Contribution219) : Option Nat :=
  if !p.indexed then none
  else if p.purpose== .trust501c18 then
    some (if p.onTime then min p.paid (min 7000 (p.gross415/4)) else 0)
  else if !p.regular then some 0
  else if p.qualified+p.roth>p.both || p.designated>p.qualified then none
  else some (min (p.qualified-p.designated) p.phased + (p.carryUsed-p.closedYearOverallowance))

def firstRows (p : Contribution219) : List EstimateLine :=
  let dollar := baseLine p.indexed
  let receipt := fun v => metTest (p.purpose==v)
  let trust := p.purpose== .trust501c18
  let joint := baseLine p.lowerJoint
  let extra := baseLine (p.indexed && p.ageAtClose≥50)
  let carry := baseLine (p.indexed && p.regular)
  let d := p.deduction
  [knownDollars d ++ missingEstimate d.isNone "Check year, Roth room, designation or excess contributions.",
   dollar p.both,dollar p.limit,dollar p.comp,receipt .simplifiedEmployer,
   baseLine trust (min 7000 (p.gross415/4)),baseLine trust 7000,fractionLine trust p.gross415 4,
   receipt .simple,dollar p.limit,dollar 5000,extra p.catchup,extra 1000,dollar p.annual,
   dollar 5000,dollar (p.annual-5000),dollar p.annual,extra p.catchup,extra 1000,
   extra (p.catchup-1000),extra p.catchup,joint p.both,joint p.limit,joint p.compensationRoom,
   joint p.comp,joint (p.compensationRoom-p.comp),joint p.spouseDeductible,joint p.spouseDesignated,
   joint p.spouseRoth,metTest p.lowerJoint,metTest (p.filing== .mfj),metTest (p.comp<p.spouseCompensation),
   taxLine true "No operative text.",receipt .rollover,baseLine (p.purpose== .endowment) p.lifeInsurancePart,
   receipt .inherited,dollar p.qualified,baseLine p.regular p.qualified,baseLine trust p.paid,
   dollar p.comp,dollar p.compensationRoom,quarterDate (p.onTime && p.paidOn.year>p.year) ⟨p.year,12,31⟩,
   taxLine true "No operative text.",baseLine (p.employerPaidToNonselfEmployee>0) p.employerPaidToNonselfEmployee,
   carry p.carryUsed,carry (p.phased-p.qualified),carry p.prior4973Eligible,carry p.qualified,
   carry p.qualified,receipt .rollover,carry (p.carryUsed-p.closedYearOverallowance),
   dollar ((p.amounts.filter (·.1== .excludedCombat112)).map Prod.snd |>.sum),
   baseLine (p.designated>0) p.designated]

def planRows (p : Contribution219) : List EstimateLine :=
  let threshold := p.threshold.getD 0
  let limited := p.indexed && p.threshold.isSome
  let d := baseLine limited
  let t := metTest
  let excess := (p.magiAfter86And469-threshold).toNat
  let cal := d threshold.toNat
  let joint := p.filing== .mfj || p.filing== .qss
  let mfs := p.filing== .mfs && !p.livedApartAllYear
  let apart := p.filing== .mfs && p.livedApartAllYear
  let spouse := limited && p.coverage== .spouseOnly
  let plans := p.covered
  let k := fun kind => t (plans.contains kind)
  let firefighter := plans.any fun a => match a with | .publicAsVolunteerFirefighter _ => true | _ => false
  let exemptFire := plans.any fun a => match a with
    | .publicAsVolunteerFirefighter benefit => benefit≤1800 | _ => false
  let exemptReserve := plans.any fun a => match a with
    | .publicAsReservist days => days≤90 | _ => false
  let starting := if mfs then 0 else if spouse then 150000 else if joint then 80000 else 50000
  [d p.afterCoverage,d (p.limit-p.afterCoverage),d excess,signedLine limited p.magiAfter86And469,cal,
   d p.band.toNat,baseLine (limited && p.afterCoverage==200) 200,d p.afterCoverage,
   t limited,signedLine limited p.magiAfter86And469,taxLine limited "Include §§86 and 469 effects.",
   taxLine limited "Ignore §§85(c),135,137,219,221,911.",cal,
   baseLine (limited && joint) threshold.toNat,baseLine (limited && !joint && !mfs) threshold.toNat,
   baseLine (limited && mfs) 0,t apart,t (p.filing== .mfs),t p.livedApartAllYear,t apart,
   t (active plans),t (active plans),k .qualified401aAnd501,k .annuity403a,k .publicPlan,
   k .sheltered403b,k .sep,k .simple,k .c18Deductible,k .eligible457b,t (exemptReserve || exemptFire),
   t exemptReserve,t exemptFire,t firefighter,t exemptFire,t spouse,baseLine (spouse && joint) threshold.toNat,
   baseLine spouse 10000,cal,d starting,d (threshold.toNat-starting),cal]

def lines (x : Contribution219) := x.firstRows ++ x.planRows
end Contribution219

def activeIRA (income : Int) : Contribution219 :=
  {year:=2026,filing:= .single,ageAtClose:=50,amounts:=[(.wages,91000)],covered:=[.qualified401aAnd501],
   magiAfter86And469:=income,paid:=8600,paidOn:=⟨2027,4,15⟩,originalReturnDeadline:=⟨2027,4,15⟩}

theorem min_ira_until_phaseout :
    (activeIRA 81000).deduction=some 8600 ∧ (activeIRA 90999).deduction=some 200 ∧
    (activeIRA 91000).deduction=some 0 ∧ (activeIRA 86000).deduction=some 4300 :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
