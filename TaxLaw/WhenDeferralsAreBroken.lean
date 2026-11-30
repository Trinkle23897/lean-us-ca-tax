import TaxLaw.CompanyBusinessTests
import TaxLaw.RateOnDeferredPay

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

def requirementsOfDeferral (x : BrokenPlan) : List Finding :=
  let p := x.participant
  let reqs := p.planTerms ++ p.actualConduct
  let fails := affected p == some true
  let clean := (planDue x).isSome
  let current := fails && clean
  let eligible := p.arrangement == .deferral
  let count := fun (test : Requirement → Bool) => countIf eligible (reqs.filter test).length
  let permitted := fun (k : Reason) => count (fun q => match q with
     | .payment z => reason z.occasion == k && permittedPayment z == some true
     | _ => false)
  let events : List Occasion := reqs.filterMap (fun q => match q with
    | .payment z => some z.occasion | _ => none)
  let undue := fun (qs : List Requirement) => qs.any (fun t => RetirementLaw.answer t == some false)
  let need : List Emergency := events.filterMap (fun z => match z with | .hardshipOn _ facts => some facts | _ => none)
  let disability : List Disability := events.filterMap (fun z => match z with | .disabledOn _ facts => some facts | _ => none)
  let elect := fun (test : Election → Bool) => count (fun t => match t with
    | .initial z => test z | _ => false)
  let amend := fun (test : FurtherElection → Bool) => count (fun t => match t with
    | .change z => test z | _ => false)
  let employee := instructionIf eligible
  [optionalAmount ((amount409 false x).map Prod.fst) ++ reviewIf (!clean) "Establish aggregation, effective date, effects, prior amounts, other inclusion and interest.",
   instructionIf (eligible && undue p.planTerms) "Noncompliant terms.",
   instructionIf (eligible && undue p.actualConduct) "Noncompliant operation.",
   amountIf current (vestedAmount x),
   instructionIf (eligible && !p.thisFailureWouldAffectParticipant) "No failure inclusion for unaffected participant.",
   optionalAmount ((amount409 false x).map Prod.snd) ++ optionalAmount ((amount409 true x).map Prod.snd),
   amountIf current x.federalPremiumInterest ++ instructionIf current "Combined premium interest entered once.",
   shareIf current (vestedAmount x) 5,
   employee "Hypothetical underpayments from later of first deferral or vesting at underpayment rate plus one point.",
   countIf eligible events.length ++ employee "Count authorized payments by triggering event.",
   permitted .separation,
   permitted .disability,
   permitted .death,
   permitted .schedule,
   permitted .companyChange,
   permitted .emergency,
   employee "Listed company key employee waits six months after separation or earlier death.",
   countIf eligible need.length,
   countIf eligible (need.filter (fun z => z.severeFinancialHardship && z.reason != .other)).length,
   countIf eligible (need.filter (fun z => (checkEmergency z).any Prod.snd)).length ++ employee "Net relief against need. Include reasonable distribution taxes.",
   countIf eligible (disability.filter RetirementLaw.disabled).length,
   countIf eligible (disability.filter (fun z => RetirementLaw.disabled z && z.unableToPerformAnySubstantialGainfulActivity)).length,
   countIf eligible (disability.filter (fun z => RetirementLaw.disabled z && z.replacementMonthsUnderEmployerAccidentOrHealthPlan ≥ 3)).length,
   count (fun t => match t with | .payment z => z.accelerated && !z.accelerationPermittedByRegulation | _ => false) ++ employee "Prohibit unapproved acceleration.",
   elect (fun z => timelyElection z == some true),
   elect (fun z => z.madeIrrevocable.year < z.yearOfServices || z.otherTimePermittedByRegulations),
   elect (fun z => z.firstYear.any (firstThirty z.madeIrrevocable)),
   elect (fun z => z.performancePeriod.any (bySixMonths z.madeIrrevocable)),
   amend (fun z => validChange z == some true),
   amend (fun z => (afterTwelve z).stamp ≤ z.effective.stamp),
   amend (fun z => !fiveYearTest z.kind || (afterFive z).stamp ≤ z.replacement.stamp),
   amend (fun z => z.kind == .schedule && (afterTwelve z).stamp ≤ z.firstScheduled.stamp)]
end TaxLaw.CorporateEarningsLaw
