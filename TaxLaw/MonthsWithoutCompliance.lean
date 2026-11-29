import TaxLaw.DoctorsAndParticipatingCompanies
namespace TaxLaw.AnnualTaxLaw
open Lean
open Expense (Information Housing Kind Appeal eachMonth required noticeOK covered omitted violation)

def reportMonths (company : Bool) (x : Information) : Option (List Nat) :=
  if !noticeOK x || (company && x.excusedForReasonableCauseWithoutWillfulNeglect) then none
  else some (eachMonth (omitted x))

def WholeCalendarMonth (first : Nat) (released : Option Date) (n : Nat) :=
  let date := California.Date.mk 2025 n 1
  1≤n ∧ n≤12 ∧ first≤civilDay date ∧
       ∀ d, released=some d → (Procedure.months date 1).stamp ≤ d.stamp

theorem count_from_first_day (test : Nat → Bool) (n : Nat) :
    n ∈ eachMonth test ↔ 1≤n ∧ n≤12 ∧ test (n-1) := by
  simp only [eachMonth,List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨i,⟨l,h⟩,rfl⟩; exact ⟨by omega,by omega,by simpa using h⟩
  · rintro ⟨a,b,h⟩; exact ⟨n-1,⟨by omega,h⟩,by omega⟩

theorem exclude_release_day (start : Nat) (stop : Option Date) (n : Nat) :
    n ∈ eachMonth (covered start stop) ↔ WholeCalendarMonth start stop n := by
  rw [count_from_first_day]
  cases stop <;> simp [covered,WholeCalendarMonth] <;> grind

def propertyDisability (x : Information) :=
  x.assessedByCaliforniaCounty ∧ ¬x.homeownerExemption ∧ x.owner ∧ x.realProperty ∧
   x.absentFalseMisleadingOrIncomplete ∧ ¬x.excusedForReasonableCauseWithoutWillfulNeglect

theorem sixty_days_then_whole_months (x : Information) (n : Nat) :
    n∈eachMonth (omitted x) ↔ propertyDisability x ∧
      WholeCalendarMonth (civilDay x.due+60) x.ftbSatisfied n := by
  rw [←exclude_release_day,count_from_first_day,count_from_first_day]
  simp [omitted,Expense.sanctioned,required,propertyDisability];grind

theorem owner_report_list (co : Bool) (x : Information) (v : List Nat) :
    reportMonths co x=some v ↔ noticeOK x ∧
      ¬(co ∧ x.excusedForReasonableCauseWithoutWillfulNeglect) ∧
      v=eachMonth (omitted x) := by simp [reportMonths]; grind

/-- A written request under §18642. Reasonable cause under (c)
    and (d) is evaluated on a failure to file. This does not
    resolve the effect of an affirmatively false return. -/
structure RequestedRecord where
  ownerOrTransferor : Bool
  owner : Bool
  realPropertyOrMobilehome : Bool
  assessedByCounty : Bool
  homeownersExemption : Bool
  daysWrittenNoticeBeforeDue : Nat
  daysLateBeforeFilingOrAsOf : Nat
  reasonableCauseEstablished : Bool
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson

structure OwnerResponse where
  mustFileIdentification : Bool
  daysNoticeSufficient : Bool
  invokes19183 : Bool
  invokes17299_9 : Bool
  identificationForTaxUseOnly : Bool
  deriving Repr, ToJson, DecidableEq

def demand (x : RequestedRecord) : OwnerResponse :=
  let subject := (x.ownerOrTransferor || x.owner) && x.realPropertyOrMobilehome &&
      x.assessedByCounty && !x.homeownersExemption
  let exposure := subject && (!x.reasonableCauseEstablished || x.willfulNeglect)
  ⟨subject,x.daysWrittenNoticeBeforeDue≥60,exposure && x.daysLateBeforeFilingOrAsOf>0,
   exposure && x.owner && x.daysLateBeforeFilingOrAsOf>60,subject⟩

theorem penalty_then_sanction (x : RequestedRecord) (v : OwnerResponse) :
    some (demand x) = some v ↔
     (v.mustFileIdentification ↔ (x.ownerOrTransferor ∨ x.owner) ∧ x.realPropertyOrMobilehome ∧
         ¬x.homeownersExemption ∧ x.assessedByCounty) ∧
     (v.daysNoticeSufficient ↔ x.daysWrittenNoticeBeforeDue≥60) ∧
     (v.invokes19183 ↔ v.mustFileIdentification ∧ x.daysLateBeforeFilingOrAsOf>0 ∧
        ¬(x.reasonableCauseEstablished ∧ ¬x.willfulNeglect)) ∧
     (v.invokes17299_9 ↔ v.invokes19183 ∧ x.owner ∧ x.daysLateBeforeFilingOrAsOf>60) ∧
     v.identificationForTaxUseOnly=v.mustFileIdentification := by
  obtain ⟨a,b,c,d,e⟩ := v
  have same (v s : Bool) : s=v ↔ (v=true ↔ s=true) := by cases v <;> cases s <;> simp
  simp only [demand,Option.some.injEq,OwnerResponse.mk.injEq,
             same a,same b,same c,same d,same e,Bool.and_eq_true,Bool.or_eq_true,
             Bool.not_eq_true',decide_eq_true_eq]
  grind

def requested (days : Nat) : RequestedRecord := ⟨true,true,true,true,false,60,days,false,false⟩
end TaxLaw.AnnualTaxLaw
