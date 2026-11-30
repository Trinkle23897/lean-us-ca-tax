import TaxLaw.ContinuingRegistration
import TaxLaw.IndividualEstimateLaw

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw StateOwner
open California (Date)

inductive DutyAssignment where
  | homelandOrCombatOrder | processingOrTraining | permanentChange | other
  deriving Repr, DecidableEq, FromJson, ToJson
structure DeployedOwner where
  soleArmedForcesMember : Bool
  assignment : DutyAssignment
  stateTotalIncome : Nat
  receipts : Nat
  expenses : Nat
  ceasedUnderFTBRules : Bool
  deriving Repr, FromJson, ToJson

def dutyRecord (s : DeployedOwner) : CallUp :=
  ⟨s.soleArmedForcesMember && s.assignment == .homelandOrCombatOrder,
    s.assignment == .processingOrTraining || s.assignment == .permanentChange,
    s.receipts,s.expenses,s.ceasedUnderFTBRules⟩

structure PrivilegeYear where
  record : MembersLaw.RecordState
  yearEnd : Date
  activity23101 : Bool
  requiredUnderEntityReturnProvision : Bool
  firstYear : Bool
  qualifyingFormationOrRegistration : Option Date
  administrativeAppropriation : Nat
  oldPartnership : Option MembersLaw.OldLP := none
  windup : Option MembersLaw.FinalRecord := none
  sosFiled17707_02 : Bool := false
  military : Option DeployedOwner := none
  deriving Repr, ToJson, FromJson

def definedFirm (f : Form) (x : PrivilegeYear) :=
  MembersLaw.organized x.record.formedAsSuchUnderApplicableLaw x.record.entity == some f
def holdsRegistration (f : Form) (x : PrivilegeYear) :=
  x.record.acceptanceOrRegistration &&
    !MembersLaw.endsRegistration f x.record.qualifyingClosingEventBeforeThisYear
def privilegeApplies (f : Form) (x : PrivilegeYear) :=
  definedFirm f x && x.record.yearStart.year ≥ 1997 &&
    (holdsRegistration f x || x.activity23101 && (f == .llc || x.requiredUnderEntityReturnProvision))

def firstRegistrations (x : PrivilegeYear) : MembersLaw.NewRegistrant :=
  let start := x.record.yearStart
  let formed := x.qualifyingFormationOrRegistration
  ⟨x.firstYear,formed.any (fun d => start.stamp ≤ d.stamp && d.stamp ≤ x.yearEnd.stamp),
    x.activity23101,x.requiredUnderEntityReturnProvision,x.administrativeAppropriation,
    start.year,(formed.map (·.year)).getD 0⟩

def deployedWaiver (x : PrivilegeYear) := x.military.any (fun s =>
    MembersLaw.dutyTax (x.record.yearStart.year,s.stateTotalIncome,dutyRecord s))
def privilegeRelief (f : Form) (x : PrivilegeYear) :=
  (!x.activity23101 && civilDay x.yearEnd - civilDay x.record.yearStart < 15) ||
  (x.windup.bind (MembersLaw.finalTax f) == some true) ||
  (f == .lp && x.oldPartnership.bind MembersLaw.retroactive == some true) ||
  (f == .llc && (x.sosFiled17707_02 || deployedWaiver x))

def privilegeReady (f : Form) (x : PrivilegeYear) :=
  let start := x.record.yearStart
  start.valid && x.yearEnd.valid && start.stamp ≤ x.yearEnd.stamp &&
    civilDay x.yearEnd - civilDay start < 366 &&
    x.record.nominalReturnDue.valid && x.qualifyingFormationOrRegistration.all (·.valid) &&
    x.windup.all (fun z => MembersLaw.lastComplete f z &&
      (z.didBusinessThereafter || !x.activity23101) && z.submittedFinal.stamp ≥ start.stamp) &&
    x.oldPartnership.all (fun z => f == .lp && (MembersLaw.retroactive z).isSome &&
      (MembersLaw.retroactive z != some true || !x.activity23101)) &&
    (f == .llc || (!x.sosFiled17707_02 && x.military.isNone)) &&
    (!x.sosFiled17707_02 || x.firstYear && !x.activity23101)

def privilegeAmount (f : Form) (x : PrivilegeYear) : Option Nat :=
  if !privilegeReady f x then none
  else if privilegeApplies f x && !privilegeRelief f x then
    some (MembersLaw.firstPrivilege true (firstRegistrations x))
  else some 0

theorem four_hundred_iff (f : Form) (x : PrivilegeYear) :
    privilegeAmount f x = some 400 ↔ privilegeReady f x ∧ privilegeApplies f x ∧
    ¬privilegeRelief f x ∧ x.firstYear ∧ x.requiredUnderEntityReturnProvision ∧
    2027 ≤ x.record.yearStart.year ∧ x.record.yearStart.year ≤ 2029 := by
  have a := (MembersLaw.separate_first_years true (firstRegistrations x) _).mp rfl
  simp only [privilegeAmount, Bool.and_eq_true,Bool.not_eq_true']
  have m := a.2.2
  change MembersLaw.firstPrivilege true (firstRegistrations x) = 400 ↔
    true = true ∧ x.firstYear ∧ x.requiredUnderEntityReturnProvision ∧
      2027 ≤ x.record.yearStart.year ∧ x.record.yearStart.year ≤ 2029 at m
  grind

def privilegePosted (f : Form) (x : PrivilegeYear) :=
  let n := privilegeAmount f x
  baseLine n.isSome (n.getD 0) ++ missingEstimate n.isNone "Verify dates, legal form and eligibility for any relief."
def stillRegistered (f : Form) (x : PrivilegeYear) :=
  taxLine (definedFirm f x && holdsRegistration f x) "Registration covers this year or part-year."
def finalReminder (f : Form) (x : PrivilegeYear) :=
  taxLine (definedFirm f x && x.record.designatedFinalReturn) "FTB must notify the filer of continuing annual-tax obligations."
def annualDate (f : Form) (x : PrivilegeYear) :=
  quarterDate ((privilegeAmount f x).any (· > 0))
    (if f == .llc then Returns.fifteenth x.record.yearStart 3 else x.record.nominalReturnDue)
def earlyFees (f : Form) (x : PrivilegeYear) :=
  baseLine (privilegeReady f x && privilegeApplies f x && MembersLaw.firstPrivilege true (firstRegistrations x) == 0) 0
def budgetYear (x : PrivilegeYear) :=
  taxLine (x.administrativeAppropriation ≥ 1) "The first-year exemption meets the budget appropriation threshold."

def lpPrivilegeRows (x : PrivilegeYear) : List EstimateLine :=
  [privilegePosted .lp x,stillRegistered .lp x,finalReminder .lp x,annualDate .lp x,
   taxLine (definedFirm .lp x) "At least two persons with general and limited partners.",
   baseLine (privilegeReady .lp x && x.oldPartnership.bind MembersLaw.retroactive == some true) 0,
   earlyFees .lp x,budgetYear x,baseLine (privilegeAmount .lp x == some 400) 400]

def llpPrivilegeRows (x : PrivilegeYear) : List EstimateLine :=
  let termination := fun e => taxLine (definedFirm .llp x && x.record.qualifyingClosingEventBeforeThisYear == e)
    "The registration ground ends."
  [privilegePosted .llp x,stillRegistered .llp x,
   termination .llpNotice,termination .foreignLLPWithdrawal,termination .llpDissolvedAndWoundUp,
   annualDate .llp x,finalReminder .llp x,earlyFees .llp x,budgetYear x,
   baseLine (privilegeAmount .llp x == some 400) 400]

def llcPrivilegeRows (x : PrivilegeYear) : List EstimateLine :=
  let t := x.record.yearStart.year
  let inPeriod := definedFirm .llc x && 2020 ≤ t && t < 2030
  let kind := fun k => inPeriod && x.military.any (fun d => d.assignment == k)
  [privilegePosted .llc x,stillRegistered .llc x,finalReminder .llc x,annualDate .llc x,
   taxLine (definedFirm .llc x) "Eligible LLC outside corporation and §23701h/x exemptions.",
   taxLine (privilegeReady .llc x && x.sosFiled17707_02) "Apply §23153(f)(1) alone. No reimbursement of prior annual tax or fees.",
   baseLine (privilegeReady .llc x && deployedWaiver x) 0,
   taxLine inPeriod "FTB may define cessation and issue implementing regulations.",
   taxLine inPeriod "Apply deployment, loss and size tests.",
   taxLine (kind .homelandOrCombatOrder) "Active service during a qualifying executive order.",
   taxLine (kind .processingOrTraining) "Training or processing alone is excluded.",
   taxLine (kind .permanentChange) "Permanent transfer is excluded.",
   taxLine (inPeriod && x.military.any (fun d => d.expenses > d.receipts)) "Loss.",
   taxLine (inPeriod && x.military.any (fun d => d.stateTotalIncome ≤ 250000)) "Small business.",
   taxLine (t ≥ 2030) "Deployment relief has expired under this version.",
   earlyFees .llc x,budgetYear x,baseLine (privilegeAmount .llc x == some 400) 400]

def openingBusiness (f : Form) (y : Nat) : PrivilegeYear :=
  let entry := {MembersLaw.registered f with
    designatedFinalReturn := false
    yearStart := ⟨y,1,1⟩
    nominalReturnDue := ⟨y+1,3,15⟩}
  {record := entry
   yearEnd := ⟨y,12,31⟩
   activity23101 := true
   requiredUnderEntityReturnProvision := true
   firstYear := true
   qualifyingFormationOrRegistration := some ⟨y,1,1⟩
   administrativeAppropriation := 1}

theorem first_year_intervals :
    privilegeAmount .llc (openingBusiness .llc 2023) = some 0 ∧
    privilegeAmount .llc (openingBusiness .llc 2026) = some 800 ∧
    privilegeAmount .lp (openingBusiness .lp 2027) = some 400 ∧
    privilegeAmount .llp (openingBusiness .llp 2029) = some 400 ∧
    privilegeAmount .llc (openingBusiness .llc 2030) = some 800 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
