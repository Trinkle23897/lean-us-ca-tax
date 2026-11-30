import TaxLaw.CaliforniaCeilingDates

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ConstructionLaw (PaidAfter Revised Rulemaking payout election window adjust
  administration checkGroup originVersion inForce testOf)

structure ElectedCreditFacts where
  taxpayer : PaidAfter
  revision : Revised
  agency : Rulemaking
  deriving Repr, ToJson, FromJson

def capitalElectionRows (co : Bool) (x : ElectedCreditFacts) : List Finding :=
  let f := x.taxpayer
  let claim := f.origin
  let start := claim.tested.unit.year
  let later := start ≥ 2027
  let group := checkGroup (originVersion later) claim.tested
  let pool := election later co claim
  let s := claim.allOwnersInUnitOrder.find? (·.owner == f.receiveAs)
  let ok := pool.isSome && s.isSome
  let share := (s.map (·.portionToConvert)).getD 0
  let paid := payout later co f
  let out := paid.getD ⟨0,0,0⟩
  let corrected := adjust (x.revision.originYear ≥ 2027) x.revision
  let math := corrected.any (·.asMathematicalError)
  let reason := x.revision.reason
  let agency := administration true x.agency
  [optionalAmount pool,
   centsIf paid.isSome out.toTax ++ centsIf paid.isSome out.toOtherBalances ++ centsIf paid.isSome out.cash,
   instructionIf group.isSome "Determine the amount eligible for conversion and the owner's annual share.",
   centsIf ok (20*share),
   optionalAmount (group.map Conform.Capped.solelyBecauseOfCap),
   amountIf ok ((s.map (·.passedFromPartnershipSOrLlc)).getD 0),
   amountIf ok ((s.map (·.originallyAssigned)).getD 0),
   amountIf (ok && claim.tested.unit.requiredOrAuthorizedCombined) (pool.getD 0),
   optionalAmount (group.map Conform.Capped.available),
   countIf (ok && window later f) (f.periodsAfter-2),
   instructionIf (!f.sameOwnerNoAttemptToReassign) "No reassignment of the annual refundable credit.",
   instructionIf pool.isSome "Election covers the entire eligible amount of this taxable period.",
   countIf (inForce (originVersion later) (testOf claim.tested) == some true) start,
   instructionIf pool.isSome "Irrevocable election made on an original timely return." ++
    reviewIf (group.isSome && pool.isNone)
     "Check timely original filing, Forms 3870 for the owners, prescribed allocation and convertible amount.",
   instructionIf math "Correct as a mathematical error.",
   instructionIf (math && reason == .noValidElection) "Disallow an annual claim without a valid election.",
   instructionIf (math && reason == .earlierOverstatement)
     "Correct the overstated carryover or annual amount derived from the earlier overstatement.",
   instructionIf (math && reason == .netTaxChanged) "Correct the credit after recalculating tax.",
   centsIf math ((corrected.map (·.mayAssessUnder19051)).getD 0),
   instructionIf agency.1 "FTB may prescribe necessary or appropriate regulations.",
   instructionIf agency.2 "Government Code Chapter 3.5 does not govern this FTB issuance.",
   dateIf true ⟨2037,12,1⟩ ++ instructionIf (start ≤ 2025)
     "The 2025 statute scheduled repeal on December 1, 2034. The 2026 amendment extended the deadline."]

def deferredCapExample (co : Bool) : ElectedCreditFacts :=
  ⟨ConstructionLaw.beginPayment false co,ConstructionLaw.adjustedTax false,
    ⟨true,true,.regulations⟩⟩

theorem group_paid_to_same_owner_only :
    let f := (deferredCapExample true).taxpayer
    (payout false true f).map (·.cash) = some 3000000 ∧
    (payout false true { f with receiveAs := 2 }).map (·.cash) = some 7000000 ∧
    (payout false true { f with sameOwnerNoAttemptToReassign := false }) = none :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
