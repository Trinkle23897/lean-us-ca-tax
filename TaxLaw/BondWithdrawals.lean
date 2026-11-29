import TaxLaw.BondObligations
namespace TaxLaw.AlcoholLaw
open SourceReading Procedure Merchants Lean
open DrinkTaxes
inductive Use where
  | approvedDenatured | publicNonbeverage | nonprofitOrResearchNonbeverage
  | export | wine5373 | bondedForExport | shipOrAircraft | foreignZone | customsPendingExport
  | proprietorResearchNotConsumerOrMarket | article5002 | eligibleFuel | nonbeverageWine
  | temporarySanitizer | unrelated
  deriving Repr,DecidableEq,ToJson,FromJson
inductive Effect where
  | noSpecialTreatment | withoutPayment | freeOfTax
  deriving Repr,DecidableEq,ToJson
structure Withdrawal where
  purpose : Use
  removed : Date
  statutoryUseAndRecipientQualified : Bool
  resaleOrMadeIntoProductForSale : Bool
  other5271SpecifiedUseOrRecovery : Bool
  taxPaidOrDeterminedAlready : Bool
  fromBond : Bool
  publicEligible5272b : Bool
  effectivePermitWhenRequired : Bool
  exportBondConditionMet : Bool
  requiredSeparateUserBond : Bool
  postedSeparateUserBond : Bool
  categoryOtherAuthorizationsAndSpecificExceptionStatusConfirmed : Bool
  deriving Repr, ToJson, FromJson
def requiresPermit (q : Withdrawal) := q.purpose==.publicNonbeverage ||
   q.purpose==.nonprofitOrResearchNonbeverage || q.other5271SpecifiedUseOrRecovery
def requiresUserBond (q : Withdrawal) := requiresPermit q && !q.publicEligible5272b && q.requiredSeparateUserBond
def qualifies (q : Withdrawal) := q.fromBond && q.statutoryUseAndRecipientQualified &&
 !q.taxPaidOrDeterminedAlready && (!requiresPermit q || q.effectivePermitWhenRequired) &&
 (!requiresUserBond q || q.postedSeparateUserBond)
def treatment (q : Withdrawal) : Effect :=
 if !qualifies q then .noSpecialTreatment else
 match q.purpose with
 | .approvedDenatured | .publicNonbeverage | .article5002 | .eligibleFuel => .freeOfTax
 | .nonprofitOrResearchNonbeverage => if q.resaleOrMadeIntoProductForSale then .noSpecialTreatment else .freeOfTax
 | .temporarySanitizer => if q.removed.year==2020 then .freeOfTax else .noSpecialTreatment
 | .unrelated => .noSpecialTreatment
 | .export | .customsPendingExport => if q.exportBondConditionMet then .withoutPayment else .noSpecialTreatment
 | _ => .withoutPayment
theorem no_expired_credit (q : Withdrawal) (y : q.removed.year = 2025) (k : q.purpose=.temporarySanitizer) :
  treatment q = .noSpecialTreatment := by simp [treatment,k,y]
theorem agency_bond_only (q : Withdrawal) (g : q.publicEligible5272b) (r : q.purpose=.publicNonbeverage) :
  requiresPermit q ∧ requiresUserBond q=false := by simp [requiresPermit,requiresUserBond,g,r]
structure Duties where
  userPermit : Bool
  userBond : Bool
  userRecordsAndReturns : Bool
  treatmentOnWithdrawal : Effect
  deriving Repr,ToJson,DecidableEq
def duties (q : Withdrawal) : Except String Duties :=
 if !q.removed.valid2025 || !q.categoryOtherAuthorizationsAndSpecificExceptionStatusConfirmed ||
    (q.purpose==.publicNonbeverage && !q.publicEligible5272b) then
    .error "Establish lawful scope, actor, time, qualifying use, special terms and authorizations."
 else .ok ⟨requiresPermit q,requiresUserBond q,requiresPermit q,treatment q⟩
def onRemoval (p : Use) (gotPermit : Bool) : Withdrawal :=
 ⟨p,⟨2025,6,30⟩,true,false,false,false,true,p==.publicNonbeverage,gotPermit,true,true,true,true⟩
def grant (purpose : String) := direct (fun p : Bool × Bool × Bool =>
 let (statutoryCategory,conditionsMet,approvalOrRegulationsSatisfied) := p
 statutoryCategory && conditionsMet && approvalOrRegulationsSatisfied) (fun _ => purpose)
def prohibited (condition exceptUnderStatute : Bool) := condition && !exceptUnderStatute
def restriction (effect : String) := direct (fun q : Bool × Bool => prohibited q.1 q.2) (fun _ => effect)
def ordinaryExit : Article "US:5213" :=
  ⟨direct (fun p : Bonds × Bool × Bool => withdrawal p.1 && p.2.1 && p.2.2)
    (fun (_cover,_taxPaidOrDetermined,_qualified) => "Ordinary withdrawal permitted.")⟩
def specialExit : Article "US:5214" :=
  ⟨onFacts treatment⟩
def takenBack : Article "US:5215" :=
  ⟨allowanceSix false⟩
def cross : Article "US:5244" :=
  ⟨direct (fun q : Withdrawal => q.purpose==.approvedDenatured) treatment⟩
def userPermit : Article "US:5271" :=
  ⟨onFacts requiresPermit⟩
def userCover : Article "US:5272" :=
  ⟨onFacts requiresUserBond⟩
def specialArticle : Article "US:5273" :=
  ⟨expected "Covered article producer must submit required material and satisfy approval and lawful-use rules."⟩
def enforcement : Article "US:5274" :=
  ⟨expected "Apply FTC Act sections 9 and 10 including penalties to designated jurisdiction."⟩
def userRecords : Article "US:5275" :=
  ⟨direct requiresPermit (fun _ => "User must keep required records and file returns.")⟩
def dispositions : Article "US:5291" :=
  ⟨inspection "Required covered disposals return and records under Secretary direction."⟩
def revenueProtection : Article "US:5301" :=
  ⟨expected "When necessary to protect revenue, Secretary may regulate containers under subsection (a)."⟩
def hold : Article "US:5311" :=
  ⟨onFacts (fun p : Bool × Bool × Nat × Bool =>
   let (officerReasonToBelieveUnpaidOrUnlawfulRemoval,forfeitureUndecided,elapsedHours,processOrIntervention) := p
   officerReasonToBelieveUnpaidOrUnlawfulRemoval && forfeitureUndecided && (elapsedHours≤72 || processOrIntervention))⟩
def experimental : Article "US:5312" :=
  ⟨direct (fun q : Bool × Bool × Bool × Bool => q.1 && q.2.1 && q.2.2.1 && !q.2.2.2)
  (fun (_listedResearchInstitution,_requirements,_experimentOrResearch,_saleOrNonexceptedConsumption) => Effect.withoutPayment)⟩
def customsAgency : Article "US:5313" :=
  ⟨grant "United States or its agency withdrawing from customs for own nonbeverage use free of tax."⟩
def island : Article "US:5314" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
  (fun (_puertoRicoConsent,_authorizedProductAndUse) => "No 5001(a)(9) or 7652(a)(1) tax. Apply corresponding domestic conditions.")⟩
end TaxLaw.AlcoholLaw
