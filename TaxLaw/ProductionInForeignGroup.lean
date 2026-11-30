import TaxLaw.ForeignGroupScopeAndAudit

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw
open Multistate (remedies)

def productionSection : EdgeDocument → Nat
  | .sourceAuditIncludingQuestionnaires => 1 | .knowledgeableWithAccessToPricingOrCenters => 2
  | .taxAssignmentCorrespondenceOrForeignLiability .. => 3 | .filedFederal6038SeriesOr6041 => 4
  | .domesticEquivalent .. => 5 | .stateReturnIncludingDC _ => 6
  | .netIncomeFactorsOrGeography .. => 7 | .unrelated => 0

structure DiscoveryOfGroup where
  record : RecordDuty
  response : Multistate.Production
  county : String
  petitionDenied : Bool
  relevantToExaminedItem : Bool
  grantedExtension : Bool
  deriving Repr, ToJson, FromJson

def foreignDiscoveryRows (x : DiscoveryOfGroup) : List Finding :=
  let d := x.record
  let p := x.response
  let duty := booksDuty d
  let ok := p.underElection && d.elected && duty.isSome
  let z := remedies p
  let needed := (duty.bind Prod.snd).isSome
  let req := fun (n : Nat) => ok && needed && productionSection d.item == n
  let retain := ok && duty.any Prod.fst
  let fine := ok && z.penalty > 0
  let formal := ok && x.relevantToExaminedItem && Multistate.formal p
  let challenge := formal && z.mayChallenge
  let order := quashRules (p,x.county,x.petitionDenied)
  [amountIf fine 1000 ++ reviewIf (p.underElection != d.elected || duty.isNone) "Check election and ownership facts.",
   instructionIf ok "Retain and furnish the statutory records.",
   instructionIf (req 1) "Supply US and foreign source audit materials and questionnaires.",
   instructionIf (req 2) "Identify knowledgeable officers or employees, titles and addresses.",
   instructionIf (req 3) "Disclose correspondence and foreign liability records." ++
     instructionIf (req 3 && duty.bind Prod.snd == some .discloseWithTranslation) "Include translation.",
   instructionIf (req 4) "Supply returns under §§6038 through 6038C and 6041.",
   instructionIf (req 5) "Prepare the equivalent for domestic corporations at least half owned or controlled.",
   instructionIf (req 6) "Supply each state's returns including DC.",
   instructionIf (req 7) "Furnish necessary net-income, factor or geographic data.",
   instructionIf retain "Keep through adjustment, assessment and pending appeals or litigation.",
   amountIf (fine && p.netContinuingDaysAfterFailureNotice > 90) (z.penalty-1000) ++ amountIf ok z.penalty,
   instructionIf (formal && z.courtMayExclude) "Court may exclude the requested evidence on FTB motion.",
   instructionIf ok "Net furnishing and penalty periods start no earlier than the last reasonable-cause day.",
   instructionIf (ok && p.reasonableCause) "Excuse monetary penalty." ++
     instructionIf (formal && Multistate.documentExcuse p) "Excuse documentary nonproduction." ++
     instructionIf (formal && p.onlyForeignPenaltyBasis && !p.inCameraAccepted) "Foreign sanctions alone fail the evidentiary excuse.",
   instructionIf formal "Formal request after normal process, sent registered or certified to last known address.",
   instructionIf formal "Time and place stated.",instructionIf formal "Prior insufficiency explained.",
   instructionIf formal "Materials described.",instructionIf formal "Consequences stated.",
   instructionIf challenge "Petition to quash through day 90. FTB may seek compliance.",
   instructionIf (challenge && order.1) "Competent superior court." ++
     instructionIf (ok && x.petitionDenied) "Denial is a final appealable order.",
   instructionIf (ok && z.suspendsPenaltyClock) "Suspend the penalty grace period while petition is pending.",
   instructionIf (ok && x.relevantToExaminedItem) "Material or relevant documentation.",
   reviewIf (ok && x.grantedExtension) "Confirm the scope of the §25112(k) order and reflect it in net time.",
   instructionIf (ok && z.suspendsLimitationClock) "Suspend assessment, collection and prosecution limits through appeals."]

def federalDocuments (day : Nat) : DiscoveryOfGroup :=
  ⟨⟨true,true,false,true,.domesticEquivalent true ⟨50,100⟩⟩,Multistate.documents day,"San Francisco",false,true,false⟩

theorem last_challenge_day_already_late_for_production :
    (remedies (federalDocuments 90).response).mayChallenge = true ∧
    (remedies {(federalDocuments 90).response with substantialComplianceDay := some 90}).courtMayExclude = true ∧
    (remedies (federalDocuments 90).response).penalty = 1000 ∧
    (remedies (federalDocuments 91).response).penalty = 2000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
