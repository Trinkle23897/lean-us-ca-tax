import TaxLaw.SupplementScope

namespace TaxLaw.Supp
open SourceReading Lean California

inductive TypeOfClaim where
  | household | disabled | welfareOrEnumerated | publicSchool | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Timing where
  | current | beforeDelinquency | afterwards | missing
  deriving Repr, DecidableEq, ToJson

structure Claim where
  classOfClaim : TypeOfClaim
  qualifies501c3 : Bool
  daysToEligibility : Option Nat
  claimRequired : Bool
  ownHouseholdClaimGrantedInEffect : Bool
  constructionOnExemptProperty : Bool
  exemptOtherPropertySameUse : Bool
  filedDaysAfterNotice : Option Nat
  firstDelinquencyDaysAfterNotice : Nat
  allowedValuation : Nat
  deriving Repr, ToJson, FromJson

def capDays (x : Claim) := if x.qualifies501c3 then 180 else 90
def eligible (x : Claim) := x.daysToEligibility.any (· ≤ capDays x)
def household (k : TypeOfClaim) := k == .household || k == .disabled
def carryClaim (x : Claim) :=
  !x.claimRequired || (household x.classOfClaim && x.ownHouseholdClaimGrantedInEffect) ||
  x.constructionOnExemptProperty ||
    ((x.classOfClaim == .welfareOrEnumerated || x.classOfClaim == .publicSchool) && x.exemptOtherPropertySameUse)
def whenFiled (x : Claim) : Timing :=
  if carryClaim x then .current else
    match x.filedDaysAfterNotice with
    | none => .missing
    | some d => if d ≤ 30 then .current else if d ≤ x.firstDelinquencyDaysAfterNotice then
        .beforeDelinquency else .afterwards

/-- Percent of additional assessment value, distinct from cancellation
    of tax, penalty and interest. The latter is in cents. -/
inductive Remedy where
  | valuePercent (pc : Nat) | taxPercent (pc : Nat) (capCost250 : Bool)
  deriving DecidableEq, Repr, ToJson
def remedy : TypeOfClaim → Timing → Remedy
  | _, .current => .valuePercent 100
  | _, .missing => .valuePercent 0
  | .household, .beforeDelinquency => .valuePercent 80
  | .household, .afterwards => .valuePercent 0
  | .disabled, .beforeDelinquency => .valuePercent 90
  | .disabled, .afterwards => .valuePercent 85
  | .welfareOrEnumerated, .beforeDelinquency => .taxPercent 90 true
  | _, .beforeDelinquency => .taxPercent 90 false
  | _, .afterwards => .taxPercent 85 true

def recovery (total pc : Nat) (cap : Bool) :=
  max ((min pc 100*total+50)/100) (if cap then total-25000 else 0)

structure Relief where
  eligible : Bool
  filing : Timing
  amountAvailable : Nat
  previousPreserved : Nat
  addedCents : Nat
  cancelOrRefundCents : Nat
  deriving Repr, ToJson, DecidableEq

structure SupplementalClaim where
  applicant : Claim
  previouslyExemptOnRoll : Nat
  positiveAssessment : Nat
  taxPenaltyAndInterestOnAdditionalExemptionCents : Nat
  deriving Repr, ToJson, FromJson

def claim (x : SupplementalClaim) : Relief :=
  let a := x.applicant
  let t := whenFiled a
  let ok := eligible a
  let available := if ok then min x.positiveAssessment (a.allowedValuation-x.previouslyExemptOnRoll) else 0
  let (v,c) := match remedy a.classOfClaim t with
    | .valuePercent pc => (available*pc,0)
    | .taxPercent pc cap =>
        (0,if available = 0 then 0 else recovery x.taxPenaltyAndInterestOnAdditionalExemptionCents pc cap)
  ⟨ok,t,available,x.previouslyExemptOnRoll,v,c⟩

def preserve : Article "CA:75.20" := ⟨direct (fun _ => true) (fun p => (claim p).previousPreserved)⟩
def grant : Article "CA:75.21" :=
  ⟨checked (fun _ => true) (fun s => whenFiled s.applicant != .current)
    (fun s => {claim s with addedCents := (claim s).amountAvailable*100,cancelOrRefundCents := 0})
    claim claim (by
      intro s _; cases h : whenFiled s.applicant <;> simp [claim,h,remedy])⟩
def qualifyTime : Article "CA:75.22" := ⟨direct (fun c => !c.qualifies501c3) eligible⟩
def specialTime : Article "CA:75.24" := ⟨direct Claim.qualifies501c3 eligible⟩

theorem preserve_previous (x : SupplementalClaim) :
    (claim x).previousPreserved = x.previouslyExemptOnRoll := by
  simp [claim]
theorem cancellation_bounds (total pct : Nat) :
    total - recovery total pct true ≤ 25000 := by simp [recovery]; omega

def exemptionSample (kind : TypeOfClaim) (eligibleDay fileDay : Nat) : SupplementalClaim :=
  let home := household kind
  ⟨⟨kind,!home,some eligibleDay,true,false,false,false,some fileDay,110,
      if kind == .disabled then 175298 else if home then 7000 else 500000⟩,0,500000,500000⟩

theorem timely_distinct :
    (claim (exemptionSample .household 90 31)).addedCents = 560000 ∧
    (claim (exemptionSample .household 91 30)).addedCents = 0 ∧
    (claim (exemptionSample .welfareOrEnumerated 180 35)).cancelOrRefundCents = 475000 ∧
    (claim (exemptionSample .other 180 35)).cancelOrRefundCents = 450000 ∧
    (claim (exemptionSample .welfareOrEnumerated 181 35)).cancelOrRefundCents = 0 := by decide +kernel
end TaxLaw.Supp
