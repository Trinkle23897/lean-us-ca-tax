import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.Procedure

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)

inductive NonprofitForm where
  | nonprofit5059or5060or5061 | foreign5053 (qualifiedInCalifornia : Bool) | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Amounts payable in one certified taxable year. The fourth field
    includes all income and unrelated-business tax and its incidents. -/
structure UnpaidYear where
  minimum23153 : Nat
  associatedInterestAndPenalties : Nat
  separatePenalty19141 : Nat
  otherUnpaid : Nat
  deriving Repr, ToJson, FromJson

structure EndingCharity where
  corporation : NonprofitForm
  operatedBefore : Bool
  stateExemptionRevoked23777a : Bool
  federalExemptionRevoked6033j : Bool
  neverActiveSinceCaliforniaIncorporation : Bool
  activeForPecuniaryGainDuringThisYear : Bool
  certifiedInactivityUnderPenaltyOfPerjuryForYear : Bool
  provedAllOperationsCeasedAtFiling : Bool
  writtenRequestFiledOn : Option Date
  asOf : Date
  dissolvedOn : Option Date
  businessRestartedSinceRequest : Bool
  unpaid : UnpaidYear
  deriving Repr, ToJson, FromJson

def qualifiedCharity (x : EndingCharity) :=
  (x.corporation == .nonprofit5059or5060or5061 || x.corporation == .foreign5053 true) &&
  ((x.operatedBefore && (x.stateExemptionRevoked23777a || x.federalExemptionRevoked6033j)) ||
   (x.corporation == .nonprofit5059or5060or5061 && x.neverActiveSinceCaliforniaIncorporation)) &&
  !x.activeForPecuniaryGainDuringThisYear && x.certifiedInactivityUnderPenaltyOfPerjuryForYear &&
  x.provedAllOperationsCeasedAtFiling

def AbatementGrounds (x : EndingCharity) :=
  x.provedAllOperationsCeasedAtFiling ∧ x.certifiedInactivityUnderPenaltyOfPerjuryForYear ∧
    ¬x.activeForPecuniaryGainDuringThisYear ∧
   ((x.neverActiveSinceCaliforniaIncorporation ∧ x.corporation = .nonprofit5059or5060or5061) ∨
    ((x.corporation = .nonprofit5059or5060or5061 ∨ x.corporation = .foreign5053 true) ∧
     ((x.stateExemptionRevoked23777a ∧ x.operatedBefore) ∨ (x.federalExemptionRevoked6033j ∧ x.operatedBefore))))

theorem lost_status_or_inactive (x : EndingCharity) : qualifiedCharity x ↔ AbatementGrounds x := by
  simp [qualifiedCharity,AbatementGrounds]
  grind

inductive Concession where
  | unavailable | contingent | effective | cancelledRetroactively
  deriving Repr,DecidableEq,ToJson

def endingDeadline (x : EndingCharity) := (Procedure.months (x.writtenRequestFiledOn.getD x.asOf) 12).stamp

def conditionalAbatement (x : EndingCharity) : Concession :=
  if x.writtenRequestFiledOn.isNone || !qualifiedCharity x then .unavailable
  else if x.businessRestartedSinceRequest then .cancelledRetroactively
  else if x.dissolvedOn.any (fun d => d.stamp ≤ endingDeadline x) then .effective
  else if x.asOf.stamp ≤ endingDeadline x then .contingent else .cancelledRetroactively

def FiledInactive (x : EndingCharity) :=
  AbatementGrounds x ∧ x.writtenRequestFiledOn ≠ none

def OnTimeDissolution (x : EndingCharity) :=
  ∃ d, x.dissolvedOn = some d ∧ d.stamp ≤ endingDeadline x

def AbatementStatus (x : EndingCharity) : Concession → Prop
  | .unavailable => ¬FiledInactive x
  | .contingent => FiledInactive x ∧ ¬x.businessRestartedSinceRequest ∧
                      ¬OnTimeDissolution x ∧ x.asOf.stamp ≤ endingDeadline x
  | .effective => FiledInactive x ∧ OnTimeDissolution x ∧ ¬x.businessRestartedSinceRequest
  | .cancelledRetroactively => FiledInactive x ∧
       (x.businessRestartedSinceRequest ∨ (¬OnTimeDissolution x ∧ endingDeadline x < x.asOf.stamp))

theorem condition_subsequent (x : EndingCharity) (k : Concession) :
    conditionalAbatement x = k ↔ AbatementStatus x k := by
  cases k <;> cases h : x.dissolvedOn <;>
    simp [conditionalAbatement,AbatementStatus,FiledInactive,←lost_status_or_inactive,OnTimeDissolution,h] <;> grind

structure AbatementAmount where
  status : Concession
  coveredCents : Nat
  remainingCents : Nat
  ftbMustPrescribeNeededRulesOutsideGov11340Chapter : Bool
  deriving Repr, DecidableEq, ToJson

def abate (x : EndingCharity) : AbatementAmount :=
  let a := x.unpaid
  let sum := a.minimum23153 + a.associatedInterestAndPenalties + a.separatePenalty19141
  let status := conditionalAbatement x
  let relief := if status == .effective || status == .contingent then sum else 0
  ⟨status,relief,sum + a.otherUnpaid - relief,true⟩

def DebtsOfNonprofit (x : EndingCharity) (v : AbatementAmount) :=
  v.ftbMustPrescribeNeededRulesOutsideGov11340Chapter ∧ AbatementStatus x v.status ∧
  v.coveredCents + v.remainingCents = x.unpaid.minimum23153 + x.unpaid.associatedInterestAndPenalties +
     x.unpaid.separatePenalty19141 + x.unpaid.otherUnpaid ∧
  (if v.status = .unavailable ∨ v.status = .cancelledRetroactively then v.coveredCents = 0
   else v.remainingCents = x.unpaid.otherUnpaid)

theorem unpaid_only (x : EndingCharity) (v : AbatementAmount) :
    abate x = v ↔ DebtsOfNonprofit x v := by
  cases v
  cases h : conditionalAbatement x <;> simp [DebtsOfNonprofit,←condition_subsequent,abate,h] <;> grind

def charityChronology (x : EndingCharity) :=
  x.asOf.valid && x.writtenRequestFiledOn.all (fun d => d.valid && d.stamp ≤ x.asOf.stamp) &&
  x.dissolvedOn.all (fun d => d.valid && d.stamp ≤ x.asOf.stamp &&
    x.writtenRequestFiledOn.all (fun f => f.stamp ≤ d.stamp))

def charityClaim (x : EndingCharity) :=
  if charityChronology x then some (abate x) else none

theorem abatement_by_year (x : EndingCharity) (v : AbatementAmount) :
    charityClaim x = some v ↔ charityChronology x ∧ DebtsOfNonprofit x v := by
  simp [charityClaim,unpaid_only]

def dissolutionPetition : EndingCharity :=
  ⟨.nonprofit5059or5060or5061,true,true,false,false,false,true,true,
    some ⟨2025,6,6⟩,⟨2026,6,7⟩,some ⟨2026,5,30⟩,false,⟨80000,11000,1500,346000⟩⟩

def abatementClaim := established "核对书面申请、解散及查询日期" abatement_by_year dissolutionPetition

theorem subsequent_restart_restores_debt :
    charityClaim dissolutionPetition = some ⟨.effective,92500,346000,true⟩ ∧
    charityClaim {dissolutionPetition with businessRestartedSinceRequest := true} =
      some ⟨.cancelledRetroactively,0,438500,true⟩ ∧
    charityClaim {dissolutionPetition with dissolvedOn := none} =
      some ⟨.cancelledRetroactively,0,438500,true⟩ := by decide +kernel
end TaxLaw.CheckCorporate
