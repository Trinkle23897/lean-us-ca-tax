import TaxLaw.StraddlingRates
namespace TaxLaw.AccountingYear
open Lean
open SourceReading
open Accounts (Year)
open California (Date)
open California.Statute (tomorrow)

def Interval.ordered (p : Interval) :=
  p.first.valid && p.last.valid && p.first.stamp ≤ p.last.stamp

/-- Treasury Regulation 1.441-3(c). None is reserved for a new corporation. -/
def testingPeriod (year : Interval) (previous : Option Interval) :=
  let endDec := Date.mk year.first.year 12 31
  previous.getD ⟨year.first,if year.last.stamp ≤ endDec.stamp then year.last else endDec⟩

theorem first_test_period (y : Interval) :
    (testingPeriod y none).first = y.first ∧
    (testingPeriod y none).last.stamp = min y.last.stamp (Date.mk y.first.year 12 31).stamp := by
  simp [testingPeriod]; split <;> omega

def employeeOwner (employee ownerProvidingServices ownsOnAnyDay : Bool) :=
  (employee || ownerProvidingServices) && ownsOnAnyDay

-- §318(a)(2)(C) attributed stock must be measured separately.
-- The tests below specify when attribution from a corporation is triggered.
def attributionFromCorporation (for441 : Bool) (valueOwned valueAll : Nat) : Bool :=
  valueAll > 0 && (if for441 then valueOwned > 0 else 20*valueOwned ≥ valueAll)

def employeeOwner269 (employee : Bool) (maxStockHeld totalAtThatDate : Nat) :=
  employee && totalAtThatDate > 0 && 10*maxStockHeld > totalAtThatDate

theorem different_ownership (held total : Nat) (positive : held > 0) (tiny : total > 20*held) :
    attributionFromCorporation true held total = true ∧
    attributionFromCorporation false held total = false ∧
    employeeOwner269 true held total = false ∧
    employeeOwner false true true = true := by
  simp [attributionFromCorporation,employeeOwner269,employeeOwner]; omega

/-- After allocation of compensation, attribution to employees, removal
    of stock owned inside the consolidated group and deduplication. -/
structure Member where
  allCost : Nat
  serviceCost : Nat
  ownerServiceCost : Nat
  lastDayExternalStockFMV : Nat
  lastDayEmployeeOwnerExternalFMV : Nat
  deriving Repr, FromJson, ToJson, DecidableEq

def Member.within (m : Member) :=
  m.ownerServiceCost ≤ m.serviceCost && m.serviceCost ≤ m.allCost &&
    m.lastDayEmployeeOwnerExternalFMV ≤ m.lastDayExternalStockFMV

def aggregate : List Member → Member
  | [] => ⟨0,0,0,0,0⟩
  | a::rest =>
    let b := aggregate rest
    ⟨a.allCost+b.allCost,a.serviceCost+b.serviceCost,a.ownerServiceCost+b.ownerServiceCost,
     a.lastDayExternalStockFMV+b.lastDayExternalStockFMV,
     a.lastDayEmployeeOwnerExternalFMV+b.lastDayEmployeeOwnerExternalFMV⟩

theorem aggregate_within (ms : List Member) (h : ms.all Member.within = true) :
    (aggregate ms).within = true := by
  induction ms with
  | nil => decide
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have := ih h.2
    simp only [Member.within,aggregate,Bool.and_eq_true,decide_eq_true_eq] at this h ⊢
    grind

def covered (isCorp : Bool) (m : Member) :=
  isCorp && 2*m.serviceCost > m.allCost && 5*m.ownerServiceCost > m.serviceCost &&
    10*m.lastDayEmployeeOwnerExternalFMV > m.lastDayExternalStockFMV

theorem three_strict_tests (m : Member) (corp : Bool) :
    covered corp m = true ↔ corp ∧ m.allCost < 2*m.serviceCost ∧
      m.serviceCost < 5*m.ownerServiceCost ∧ m.lastDayExternalStockFMV < 10*m.lastDayEmployeeOwnerExternalFMV := by
  simp [covered,and_assoc]

def month : Year → Nat
  | .calendar => 12 | .fiscal m | .weeks m .. => m | .short .. => 0

def weeklyException (x : Accounts.Period) :=
  match Accounts.ordinary x with
  | .weeks m .. => m == 12 || x.elected444.any (fun e => month e == m)
  | _ => false

def forPSC (x : Accounts.Period) :=
  if weeklyException x then Accounts.ordinary x
  else x.elected444.getD (if x.establishedBusinessPurpose then Accounts.ordinary x else Year.calendar)

def forFederal (x : Accounts.Period) :=
  if x.shortReturn.isNone && x.domesticSalesCompanyYear.isNone && x.personalServicesMandate
  then forPSC x else Accounts.period false x

theorem calendar_required (x : Accounts.Period)
    (blocked : weeklyException x = false ∧ x.elected444 = none ∧ x.establishedBusinessPurpose = false) :
    forPSC x = .calendar := by simp [forPSC,blocked.1,blocked.2.1,blocked.2.2]

structure PSC where
  cCorporation : Bool
  yearProposed : Interval
  precedingTaxYear : Option Interval
  measuredFor : Interval
  costsAndOwnershipEstablishedForAllMembers : Bool
  members : List Member
  books : Year
  validWeeksElection : Bool
  valid444Election : Option Year
  approvedBusinessPurpose : Bool
  onlyShareholderDeferral : Bool
  deriving FromJson, ToJson, Repr

structure TestReport where
  measuredFor : Interval
  totals : Member
  personalServiceCorp : Bool
  basis : Year
  deriving ToJson, Repr, DecidableEq

def matchingEnd (d : Date) : Year → Bool
  | .short .. => false
  | .calendar => d.month == 12 && d.day == 31
  | .fiscal m => d == monthEnd d.year m
  | .weeks m k near =>
     [d.year-1,d.year,d.year+1].any (fun y => weeklyEnd y m k near == d)

def services (q : PSC) : Except String TestReport := do
  let basis := testingPeriod q.yearProposed q.precedingTaxYear
  unless q.yearProposed.ordered && basis.ordered && q.measuredFor == basis &&
      q.precedingTaxYear.all (fun p => tomorrow p.last == q.yearProposed.first) do
    throw "Wrong testing period"
  unless q.costsAndOwnershipEstablishedForAllMembers && !q.members.isEmpty &&
      q.members.all Member.within && Accounts.eligibleAnnual q.books &&
      matchingEnd q.yearProposed.last q.books &&
      q.valid444Election.all Accounts.eligibleAnnual do
    throw "Confirm amounts, elections, attribution and consolidated group"
  let amounts := aggregate q.members
  let req := covered q.cCorporation amounts
  let p := Accounts.Period.mk true q.books q.validWeeksElection none none req
    (q.approvedBusinessPurpose && !q.onlyShareholderDeferral) q.valid444Election
  return ⟨basis,amounts,req,forFederal p⟩

def startUp (ownerValue : Nat) (weeks := false) : PSC :=
  let y := Interval.mk ⟨2025,6,1⟩ (if weeks then ⟨2025,12,27⟩ else ⟨2026,3,31⟩)
  ⟨true,y,none,testingPeriod y none,true,
   [⟨500000,0,0,100,ownerValue⟩,⟨1000000,1000000,210000,0,0⟩],
   if weeks then .weeks 12 5 false else .fiscal 3,weeks,none,false,true⟩

theorem psc_election :
    ((services (startUp 10)).toOption.map (·.basis)) = some (.fiscal 3) ∧
    ((services (startUp 11)).toOption.map (·.basis)) = some .calendar ∧
    ((services (startUp 11 true)).toOption.map (·.basis)) = some (.weeks 12 5 false) := by
  decide +kernel
end TaxLaw.AccountingYear
