import TaxLaw.IncomeUntilDistributed
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)

/-- Each calendar year's aggregate. This asks what is required by
    §408(i) itself, before extensions, regulated filing dates or
    Secretary-requested data. For the statutory trustee/issuer. -/
structure TrusteeReports where
  year : Nat
  simple : Bool
  contributionsWithYears : List (Nat × Nat)
  distributions : List Nat
  deriving Repr, ToJson, FromJson
structure TrusteeDuties where
  contributionDetails : List (Nat × Nat)
  distributionsAtLeastTen : Bool
  statementToIndividualsBy : Date
  singleSimpleReportToSecretaryBy : Option Date
  additionalActivityAndBalanceBy : Option Date
  deriving Repr, ToJson, FromJson

def trusteeNotice (x : TrusteeReports) : TrusteeDuties :=
  let d : Date := ⟨x.year+1,1,31⟩
  let also := if x.simple then some d else none
  ⟨x.contributionsWithYears,decide (10 ≤ x.distributions.sum),d,also,also⟩

theorem ten_dollars_in_aggregate (x : TrusteeReports) (v : TrusteeDuties) :
    some (trusteeNotice x) = some v ↔
      v.contributionDetails = x.contributionsWithYears ∧
      (v.distributionsAtLeastTen ↔ 10 ≤ x.distributions.sum) ∧
      v.statementToIndividualsBy = ⟨x.year+1,1,31⟩ ∧
      v.additionalActivityAndBalanceBy = v.singleSimpleReportToSecretaryBy ∧
      ((x.simple ∧ v.singleSimpleReportToSecretaryBy = some v.statementToIndividualsBy) ∨
       (¬x.simple ∧ v.singleSimpleReportToSecretaryBy = none)) := by
  cases v; simp [trusteeNotice]; grind

inductive ReportClause where
  | trusteeI | employerL | taxpayerO | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- 'method' names an established procedure by a numeric code.
    Only a report actually required **to the Secretary** triggers
    a copy. Participant notices are different. -/
structure Report where
  clause : ReportClause
  requiredToSecretary : Bool
  filingDate : Date
  method : Nat
  deriving Repr, ToJson, FromJson

def copyToFTB (q : Report) : Option (Option (Date × Nat)) :=
  if q.requiredToSecretary && [ReportClause.trusteeI,.employerL].contains q.clause then
    if q.filingDate.valid then some (some (q.filingDate,q.method)) else none
  else some none

def NeedsCopy (q : Report) :=
  q.requiredToSecretary ∧ (q.clause = .trusteeI ∨ q.clause = .employerL)

theorem identical_time_and_manner (q : Report) (v : Option (Date × Nat)) :
    copyToFTB q = some v ↔
      (NeedsCopy q ∧ q.filingDate.valid ∧ v = some (q.filingDate,q.method)) ∨
      (¬NeedsCopy q ∧ v = none) := by
  simp [copyToFTB,NeedsCopy]; grind

/-- Statutory core of §408(o)(4), including succeeding years.
    The Secretary may prescribe additional information and forms.
    RTC §17508 places the information on the Chapter 2 return.
    No claim that every §408 report is Form 8606. -/
structure DesignationRecord where
  made : Nat
  distributions : Nat
  earlierDesignated : Nat
  previouslyExcludable : Nat
  earlierReportTrigger : Bool
  calendarEndBalances : List Nat
  deriving Repr, ToJson, FromJson

inductive OnReturn where
  | federalChapterOneOrPrescribedForm | chapterTwoPartTenPointTwo
  deriving Repr, ToJson, FromJson, DecidableEq
structure OnStatement where
  destination : OnReturn
  currentDesignated : Nat
  distributions : Nat
  excessAtStart : Nat
  closingValue : Nat
  deriving Repr, ToJson, FromJson

def reportCurrent (ca : Bool) (x : DesignationRecord) : Option OnStatement :=
  if x.made+x.distributions+x.earlierDesignated+x.previouslyExcludable = 0 && !x.earlierReportTrigger
  then none
  else some ⟨if ca then .chapterTwoPartTenPointTwo else .federalChapterOneOrPrescribedForm,
    x.made,x.distributions,x.earlierDesignated-x.previouslyExcludable,x.calendarEndBalances.sum⟩

def Reports408o (ca : Bool) (x : DesignationRecord) (v : OnStatement) :=
  (x.earlierReportTrigger ∨ 0 < x.made ∨ 0 < x.distributions ∨
     0 < x.earlierDesignated ∨ 0 < x.previouslyExcludable) ∧
    (v.destination = .chapterTwoPartTenPointTwo ↔ ca) ∧ v.currentDesignated = x.made ∧
    v.distributions = x.distributions ∧ v.closingValue = x.calendarEndBalances.sum ∧
    v.excessAtStart+x.previouslyExcludable = max x.earlierDesignated x.previouslyExcludable

theorem succeeding_returns (ca : Bool) (x : DesignationRecord) (v : Option OnStatement) :
    some (reportCurrent ca x) = some v ↔
      (∃ r, Reports408o ca x r ∧ v = some r) ∨
      (¬x.earlierReportTrigger ∧ x.made=0 ∧ x.distributions=0 ∧
        x.earlierDesignated=0 ∧ x.previouslyExcludable=0 ∧ v = none) := by
  cases v with
  | none => simp [reportCurrent]; grind
  | some s =>
    obtain ⟨dst,now,paid,prev,bal⟩ := s
    cases dst <;> cases ca <;> simp [reportCurrent,Reports408o] <;> grind

def afterDistribution : DesignationRecord := ⟨0,0,17000,1200,true,[31000,23000]⟩
end TaxLaw.RetirementLaw
