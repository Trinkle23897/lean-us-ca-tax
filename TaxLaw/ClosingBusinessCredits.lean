import TaxLaw.StartupCreditsAtExit
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open California (Date)
open CompanyGroupLaw (TaxPayments offsetOnEnding accountsResolved)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def exitClaimDeadline (x : CompanyLife.Claim) : Date :=
  let four := Procedure.months x.lastReturnDay 48
  if four.stamp < x.chapter22LastDay.stamp then x.chapter22LastDay else four

theorem exit_deadline_uses_later_period (x : CompanyLife.Claim) :
    (exitClaimDeadline x).stamp = CompanyLife.lastDay x := by
  unfold exitClaimDeadline CompanyLife.lastDay
  dsimp only
  split <;> omega

def creditAccountReview (x : TaxPayments) :=
  reviewIf (!accountsResolved x) "Verify the dates and identify each first full business year only once."

def eligibleFirstPeriod (x : CompanyLife.FirstYear) :=
  x.commencing23222through24 && x.firstFullBusinessYearMeasuredAgain && x.ftbSatisfiedWithEvidence

inductive ClosingCredits where
  | own23201 (x : TaxPayments)
  | transfers23202 (x : TaxPayments)
  | evidence23203 (x : CompanyLife.FirstYear)
  | time23204 (x : TaxPayments)
  deriving Repr, FromJson, ToJson

def closingCreditsPlan : ClosingCredits → Plan Effect
  | .own23201 x =>
    let openYear := (offsetOnEnding x).filter (fun r => r.claimOpen && eligibleFirstPeriod x.info.self)
    ⟨"23201",[amountIf openYear.isSome (x.info.self.taxPaid - x.info.self.minimum) ++ creditAccountReview x,
      instructionIf openYear.isSome "Subtract earlier allowances, including on cessation." ++
        optionalAmount (openYear.map (·.personalCredit))]⟩
  | .transfers23202 x =>
    let openYear := (offsetOnEnding x).filter (fun r => r.claimOpen && x.info.qualifyingReorganization)
    let years := x.info.distinctPriorTransferors.filter eligibleFirstPeriod
    ⟨"23202",[amountIf openYear.isSome ((years.map (fun f => f.taxPaid - f.minimum)).sum) ++
        creditAccountReview x,
      instructionIf openYear.isSome "Net earlier allowances for each transferor separately, including a prior transfer by this transferee. Add the §23201 credit." ++
        optionalAmount (openYear.map (·.transferorCredits)) ++ optionalAmount (openYear.map (·.total))]⟩
  | .evidence23203 x =>
    ⟨"23203",[amountIf (eligibleFirstPeriod x) (CompanyLife.excess x) ++
      instructionIf (!x.ftbSatisfiedWithEvidence) "Withhold credit pending payment evidence satisfactory to FTB."]⟩
  | .time23204 x =>
    let verified := accountsResolved x && x.info.dissolvedOrWithdrew
    let d := exitClaimDeadline x.info
    let saved := x.info.claim.any (fun filed => filed.stamp ≤ d.stamp)
    ⟨"23204",[dateIf verified d ++ creditAccountReview x ++
        instructionIf (verified && saved) "Timely claim preserves the right to a later allowance, subject to the suspension bar." ++
        amountIf (verified && !saved && d.stamp < x.info.grant.stamp) 0,
      amountIf (verified && x.info.continuousFourYearSuspensionSince1975) 0 ++
        optionalAmount ((offsetOnEnding x).filter (·.claimOpen) |>.map (·.total))]⟩

abbrev closingCreditsRule := readPlan closingCreditsPlan
theorem closingCredits_cases (k : String) (q : ClosingCredits) (v : Judgments Effect) :
    resolve (closingCreditsRule k) q = some v ↔ permits (closingCreditsRule k) q v :=
  prescribed_effect _ _ _

def filedForWithdrawal (filed grant : Date) : TaxPayments :=
  let p := CompanyGroupLaw.creditWhenClosed 1
  let dates := {p.info with
    lastReturnDay := ⟨2026,4,15⟩, chapter22LastDay := ⟨2030,5,1⟩, grant := grant, claim := some filed}
  {p with info := dates}

def creditWithinPeriod := filedForWithdrawal ⟨2026,4,15⟩ ⟨2026,5,1⟩
def claimInLastMonth (day : Nat) := filedForWithdrawal ⟨2030,5,day⟩ ⟨2030,5,17⟩
def suspendedBeforeExit :=
  {creditWithinPeriod with info := {creditWithinPeriod.info with continuousFourYearSuspensionSince1975 := true}}

theorem closing_grant_after_deadline :
    (offsetOnEnding (claimInLastMonth 1)).map (·.total) = some 1100 ∧
    (offsetOnEnding (claimInLastMonth 2)).map (·.total) = some 0 ∧
    (offsetOnEnding suspendedBeforeExit).map (·.total) = some 0 := by decide +kernel

theorem duplicate_transferor_account (x : TaxPayments) (used : x.ownYearID ∈ x.priorYearIDs) :
    offsetOnEnding x = none := by
  have h : ¬ (x.ownYearID::x.priorYearIDs).Nodup := by simp [used]
  simp [offsetOnEnding,accountsResolved,h]
end TaxLaw.CorporateEarningsLaw
