import TaxLaw.SmallCourt
namespace TaxLaw.Proceedings
open SourceReading Procedure Merchants Lean
structure Appeal where
  ruled : Date
  underSmallProcedure : Bool
  otherPartyFiledInTime : Bool
  daysToFile : Option Nat
  dueAppealOnIncomeDeficiencyByTaxpayer : Bool
  contestedPortion : Nat
  courtFixedAndApprovedConditionedBondByNotice : Option Nat
  incomeOrEstateJeopardyBond : Bool
  lostByGovernmentAndCollected : Nat
  lostByGovernmentUncollected : Nat
  caseTypeFactsSecurityOrdersAndUnextendedCalendarVerified : Bool
  deriving Repr, ToJson, FromJson
def period (x : Appeal) := if x.otherPartyFiledInTime then 120 else 90
def canReview (x : Appeal) :=
  !x.underSmallProcedure && x.daysToFile.any (fun n => n ≤ period x)
def qualifyingBond (x : Appeal) :=
  x.incomeOrEstateJeopardyBond ||
  x.courtFixedAndApprovedConditionedBondByNotice.any (fun n => n ≤ 2*x.contestedPortion)
def byAppealStayed (x : Appeal) :=
  canReview x && x.dueAppealOnIncomeDeficiencyByTaxpayer && qualifyingBond x
def finalAfter (x : Appeal) : Option Date :=
  if x.underSmallProcedure || (!x.otherPartyFiledInTime && !canReview x) then some (days 90 x.ruled) else none
def disallowed (x : Appeal) :=
  if !byAppealStayed x && (canReview x || x.otherPartyFiledInTime) then
    (x.lostByGovernmentAndCollected,x.lostByGovernmentUncollected) else (0,0)
def finality : Article "US:7481" := ⟨onFacts finalAfter⟩
def appellateVenue : Article "US:7482" :=
  ⟨direct canReview (fun _ => "Subject to 28 USC 1254, US court of appeals other than Federal Circuit.")⟩
def appealWindow : Article "US:7483" := ⟨direct (fun x : Appeal => !x.underSmallProcedure)
  (fun x => (days (period x) x.ruled,canReview x))⟩
def changeSecretary : Article "US:7484" :=
  ⟨direct (fun pendingDuringChange : Bool => pendingDuringChange) (fun _ => "No name substitution required.")⟩
def appealBond : Article "US:7485" := ⟨onFacts byAppealStayed⟩
def postAppeal : Article "US:7486" := ⟨onFacts disallowed⟩
def appealLinks : Article "US:7487" := ⟨Remedy.references ["7463(b)","7474"]⟩
theorem no_bond_no_stay (x : Appeal) (h : x.courtFixedAndApprovedConditionedBondByNotice = none)
   (g : x.incomeOrEstateJeopardyBond = false) : byAppealStayed x = false := by
 simp [byAppealStayed,qualifyingBond,h,g]
theorem small_no_review (x : Appeal) (h : x.underSmallProcedure) :
  !canReview x ∧ finalAfter x = some (days 90 x.ruled) := by simp [canReview,finalAfter,h]
structure ReviewResult where
  nominalLastNotice : Option Date
  timelyAppealHere : Bool
  finalAfterNominalDayHere : Option Date
  stayUnderBondRule : Bool
  creditOrRefundWithoutClaim : Nat
  abatedWithoutClaim : Nat
  deriving Repr, DecidableEq, ToJson
def review (x : Appeal) : Except String ReviewResult := do
  let lost := x.lostByGovernmentAndCollected+x.lostByGovernmentUncollected
  if !x.ruled.valid2025 || !x.caseTypeFactsSecurityOrdersAndUnextendedCalendarVerified ||
     (x.underSmallProcedure && x.otherPartyFiledInTime) || lost > x.contestedPortion ||
     (lost>0 && (byAppealStayed x || !(canReview x || x.otherPartyFiledInTime))) then
    throw "Verify nonpartnership appeal, portion, order, dates, relief and actual collections outside stay."
  let (paid,unpaid) := disallowed x
  return ⟨if x.underSmallProcedure then none else some (days (period x) x.ruled),
    canReview x,finalAfter x,byAppealStayed x,paid,unpaid⟩
def applied (n : Nat) (prior : Bool) (bond : Option Nat := none) : Appeal :=
  ⟨⟨2025,1,15⟩,false,prior,some n,true,72000,bond,false,0,0,true⟩
end TaxLaw.Proceedings
