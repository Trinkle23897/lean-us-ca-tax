import TaxLaw.OpportunityClasses
namespace TaxLaw.StateCreditLaw
open Lean
open California (Date)

/-- Certification may precede work, or follow a qualifying offer-day
    screen and timely joint submission. A certified special veteran
    method is supplied only when authorized by 51(d)(13)(D). -/
inductive Notice where
  | alreadyCertified
  | jointRequest (screenOnOrBeforeOffer : Bool) (daysAfterStart : Nat) (certified : Bool)
  | permittedVeteranMethod
  | denied
  deriving Repr,ToJson,FromJson

def acceptedNotice : WOTCGroup → Notice → Bool
 | _,.alreadyCertified => true
 | _,.jointRequest p n q => p && n≤28 && q
 | .veteran _,.permittedVeteranMethod => true
 | _,_ => false

structure PayrollItem where
  paid : Nat
  afterNoticeOfRevocation : Bool
  forStruckOrLockedOutService : Bool
  expectedReceiptFromCustomer : Option Nat
  federallyFundedTraining : Bool
  outsideQualifyingCommunity : Bool
  deriving Repr,ToJson,FromJson

def excludedPayroll (us : Bool) (x : PayrollItem) :=
  x.afterNoticeOfRevocation || x.forStruckOrLockedOutService ||
  x.expectedReceiptFromCustomer.any (fun n => n≤x.paid) ||
  (us && (x.federallyFundedTraining || x.outsideQualifyingCommunity))

def qualifiedWage (us : Bool) (x : PayrollItem) :=
  if excludedPayroll us x then 0 else x.paid

theorem positive_margin (us : Bool) (x : PayrollItem) (v : Nat) :
    some (qualifiedWage us x)=some v ↔
       Rules.Clauses (¬x.afterNoticeOfRevocation ∧ ¬x.forStruckOrLockedOutService ∧
        (∀ n, x.expectedReceiptFromCustomer=some n → x.paid<n))
        (us ∧ (x.federallyFundedTraining ∨ x.outsideQualifyingCommunity)) 0 x.paid 0 v := by
   cases h : x.expectedReceiptFromCustomer <;> simp [h,Rules.Clauses,qualifiedWage,excludedPayroll] <;> grind

structure JobCredit where
  began : Date
  target : WOTCGroup
  notice : Notice
  previouslyEmployed : Bool
  relatedOwnerTrustOrDependent : Bool
  electedOut : Bool
  totalPayThisYear : Nat
  paidInTrade : Nat
  hoursWithGroup : Nat
  secondFamilyYear : Bool
  wagesInWindow : List PayrollItem
  reduction482e : Nat
  wagesUsedPreviously : Nat
  netWindowAndWageDefinitionConfirmed : Bool
  deriving Repr,ToJson,FromJson

def workRate (x : JobCredit) :=
  if x.hoursWithGroup<120 then 0
  else if x.secondFamilyYear then (if wageLimit x.target=10000 then 50 else 0)
  else if x.hoursWithGroup<400 then 25 else 40

def needsCommunity : WOTCGroup → Bool
  | .community .. | .summer .. => true
  | _ => false

def paidInGroup (g : WOTCGroup) (w : PayrollItem) :=
  qualifiedWage true {w with outsideQualifyingCommunity := needsCommunity g && w.outsideQualifyingCommunity}

theorem residence_only_for_two_groups (g : WOTCGroup) (w : PayrollItem) (h : ¬needsCommunity g) :
    paidInGroup g {w with outsideQualifyingCommunity:=true}=paidInGroup g w := by
  simp [paidInGroup,h]

def wageRoom (x : JobCredit) :=
  min ((x.wagesInWindow.map (paidInGroup x.target)).sum-x.reduction482e)
      (wageLimit x.target-x.wagesUsedPreviously)

def workRecord (x : JobCredit) :=
  x.began.valid && x.began.year≥2023 && x.netWindowAndWageDefinitionConfirmed &&
  x.paidInTrade≤x.totalPayThisYear && (x.wagesInWindow.map PayrollItem.paid).sum≤x.totalPayThisYear

def admittedWork (x : JobCredit) :=
  x.began.stamp≤20251231 && !x.electedOut && !x.previouslyEmployed &&
  !x.relatedOwnerTrustOrDependent && 2*x.paidInTrade>x.totalPayThisYear &&
  acceptedNotice x.target x.notice

/-- One employer, person and service year. Cent-valued credits from
    multiple rows can be summed before rounding the form entry. -/
def jobCredit (x : JobCredit) : Option Nat :=
  if workRecord x then some (if admittedWork x then workRate x*wageRoom x else 0) else none

def DeniedWork (x : JobCredit) : Prop :=
  20251231<x.began.stamp ∨ x.electedOut ∨ x.previouslyEmployed ∨ x.relatedOwnerTrustOrDependent ∨
  2*x.paidInTrade≤x.totalPayThisYear ∨ ¬acceptedNotice x.target x.notice ∨
  x.hoursWithGroup<120 ∨ (x.secondFamilyYear ∧ wageLimit x.target≠10000)

theorem work_opportunity_amount (x : JobCredit) (v : Nat) :
    jobCredit x=some v ↔ workRecord x ∧
     ((DeniedWork x ∧ v=0) ∨
     (¬DeniedWork x ∧ v=(if x.secondFamilyYear then 50 else if 400≤x.hoursWithGroup then 40 else 25)*wageRoom x)) := by
  simp [jobCredit,admittedWork,workRate,DeniedWork];grind

def plainPayroll (n : Nat) : PayrollItem := ⟨n,false,false,none,false,false⟩
def placed (first : Date) (hours wage : Nat) (g : WOTCGroup) (lag : Nat) : JobCredit :=
   ⟨first,g,.jointRequest true lag true,false,false,false,wage,wage,hours,false,[plainPayroll wage],0,0,true⟩

def opportunity (hours lag : Nat) : JobCredit :=
  placed ⟨2025,1,1⟩ hours (20*hours) (.felony true true) lag
end TaxLaw.StateCreditLaw
