import TaxLaw.LocalEscapeTime
import TaxLaw.AnnualPersonalPropertyStatements
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

structure UndervaluedLocal where
  localRoll : Bool
  returnFacts : AnnualStatement
  failureCausedShortfall : Bool
  lienValue : Nat
  enrolled : Nat
  escapeRatePpm : Nat
  unsecured2905Rate : Option Nat
  delinquencyPortions : List EscapeRoll.Portion
  claimNotDenied : Bool
  noLongerEligible : Bool
  indicatedError : Bool
  incorrectlyGrantedAmount : Nat
  assessorError : Bool
  knowinglyWrong : Bool
  untimelyNotice : Bool
  differentPurchaserForValue : Option Date
  beforeCompletion : Bool
  deriving Repr, ToJson, FromJson
def differentBuyer (x : UndervaluedLocal) :=
  let lien := x.returnFacts.lien
  x.differentPurchaserForValue.any (fun d => d.valid && CountyEqualization.within d lien ⟨lien.year,7,1⟩)
def exemptionEscape (x : UndervaluedLocal) :=
  EscapeRoll.charges (.errorClaim x.assessorError x.knowinglyWrong true x.untimelyNotice (differentBuyer x)) x.beforeCompletion
def escapeInterest (due : Bool) (parts : List EscapeRoll.Portion) :=
  regionalRow due "Add 506 interest from hypothetical delinquencies to enrollment." ++
    measured (due && !parts.isEmpty) ((EscapeRoll.interestUnits parts : Rat)/400)
def localShortfallRows (src : String) (x : UndervaluedLocal) : Plan RegionalEffect :=
  let escaped := x.localRoll && x.enrolled<x.lienValue
  let difference := x.lienValue-x.enrolled
  let omitted := escaped && x.failureCausedShortfall && annualDefault x.returnFacts
  let s := x.returnFacts.ordinary
  let waived := s.timelyWrittenApplication && s.beyondControlReasonableCauseCareWithoutWillfulNeglectAccepted && s.reliefOrdered
  let incorrect := x.incorrectlyGrantedAmount>0
  let adjustment := exemptionEscape x
  if src == "531" then
    ⟨src,[regionalRow escaped "Assess on discovery at escape-year lien value and applicable escape rate, subject to 2905." ++
      regionalAmount escaped difference ++ ppmRow escaped (x.unsecured2905Rate.getD x.escapeRatePpm),
      regionalRow omitted "Deemed escape without limiting other grounds. Apply 463 assessment addition." ++
      regionalAmount (omitted && !waived) (10*s.unreportedTangibleAssessmentDollars) ++ escapeInterest omitted x.delinquencyPortions]⟩
  else
    ⟨src,[regionalRow (x.claimNotDenied && x.noLongerEligible) "Notify assessor when homeowners' eligibility lost.",
      regionalRow (x.indicatedError || incorrect) "Redetermine eligibility." ++
        regionalRow x.noLongerEligible "Immediately cancel upon determination.",
      regionalRow incorrect "Assess exemption under 531.1." ++ regionalAmount incorrect x.incorrectlyGrantedAmount ++
      measured (incorrect && adjustment.penaltyOnValuePercent>0)
        ((x.incorrectlyGrantedAmount : Rat)*adjustment.penaltyOnValuePercent/100) ++
      escapeInterest (incorrect && adjustment.addInterest) x.delinquencyPortions ++
      regionalRow (incorrect && !adjustment.addInterest) "Forgive interest." ++
      regionalRow (incorrect && differentBuyer x) "Forgive penalty as well."]⟩
def lostHomeBenefit : UndervaluedLocal :=
  ⟨true,{delayedPostmark with channel := .office},true,20000000,19300000,10000,none,[⟨3500,2⟩],
    true,true,true,700000,false,true,true,some ⟨2025,7,1⟩,false⟩
theorem home_resale_cutoff :
    exemptionEscape lostHomeBenefit = ⟨0,false⟩ ∧
    exemptionEscape {lostHomeBenefit with differentPurchaserForValue := some ⟨2025,7,2⟩} = ⟨25,true⟩ := by decide +kernel

structure RecordedOwner where
  identifier : Nat
  start : Date
  deriving Repr, ToJson, FromJson
structure SubsequentPurchasers where
  realProperty : Bool
  assessmentYearLien : Date
  nextLien : Date
  assessment : Date
  securedEntryShowingDate : Date
  bonaFidePurchases : List Date
  bonaFideEncumbrances : List Date
  missingRequiredReport : Bool
  escapeFromUnrecordedTransfer : Option Date
  yearsCorrectedAndEnrolled : List (Nat × Nat × Nat)
  securedEscapeRatePpm : Nat
  orderInterest : Bool
  portions : List EscapeRoll.Portion
  prorationResolution : Bool
  ownerAtLien : Nat
  successiveRecordOwners : List RecordedOwner
  currentOwner : Nat
  tax : Nat
  deriving Repr, ToJson, FromJson
def purchasedAfterJuly (x : SubsequentPurchasers) (p : Date) :=
  p.valid && p.stamp>x.assessmentYearLien.year*10000+701
def ownershipMissed (x : SubsequentPurchasers) :=
  x.realProperty && x.missingRequiredReport && x.escapeFromUnrecordedTransfer.isSome
def interveningForValue (x : SubsequentPurchasers) :=
  x.realProperty && (x.bonaFidePurchases++x.bonaFideEncumbrances).any (fun d =>
    let special := ownershipMissed x && x.escapeFromUnrecordedTransfer.any (fun t => t.stamp≤d.stamp)
    EscapeRoll.unsecured (purchasedAfterJuly x d) special
      (d.valid && d.stamp<x.assessment.stamp && (special || d.stamp<x.securedEntryShowingDate.stamp)) true)
def splitEscape (x : SubsequentPurchasers) :=
  x.realProperty && x.prorationResolution && x.bonaFidePurchases.any (fun d =>
    purchasedAfterJuly x d && d.stamp<x.assessment.stamp)
def ownerSpans (endDay : Date) (v : RecordedOwner) :
    List RecordedOwner → Option (List (Nat × Nat))
  | [] => if v.start.valid && endDay.valid && v.start.stamp<endDay.stamp then
      some [(v.identifier,civilDay endDay-civilDay v.start)] else none
  | a::rest => do
    guard (v.start.valid && v.start.stamp≤a.start.stamp)
    let days := civilDay a.start-civilDay v.start
    return (v.identifier,days)::(← ownerSpans endDay a rest)
def proratedEscape (x : SubsequentPurchasers) : Option (List (Nat × Rat)) := do
  guard (splitEscape x)
  guard (x.bonaFidePurchases.all fun d => d.stamp≤x.assessmentYearLien.stamp || d.stamp≥x.nextLien.stamp ||
    x.successiveRecordOwners.any (fun v => v.start == d))
  let spans ← ownerSpans x.nextLien ⟨x.ownerAtLien,x.assessmentYearLien⟩ x.successiveRecordOwners
  let time := civilDay x.nextLien-civilDay x.assessmentYearLien
  return spans.map fun pair => (pair.1,(x.tax : Rat)*pair.2/time)
def subsequentBuyerRows (src : String) (x : SubsequentPurchasers) : Plan RegionalEffect :=
  let affected := ownershipMissed x
  let protectedName := interveningForValue x
  let split := splitEscape x
  let shares := proratedEscape x
  let multiple := (x.bonaFidePurchases.filter fun d =>
    x.assessmentYearLien.stamp≤d.stamp && d.stamp<x.nextLien.stamp).length>1
  let unsecured := fun b => regionalRow b "No realty lien. Collect unsecured in escape-year assessee's name at secured escape-year rate."
  let transfer := x.escapeFromUnrecordedTransfer.getD x.assessment
  ⟨src,[unsecured (protectedName && !split && !affected) ++ ppmRow protectedName x.securedEscapeRatePpm,
    regionalRow affected "Reappraise at transfer. Enroll subsequent years' differences with entry date." ++
      startsOn affected transfer ++ unsecured (affected && protectedName && !split) ++
      regionalRow (affected && !protectedName && !split) "Use secured roll." ++ ppmRow affected x.securedEscapeRatePpm ++
      x.yearsCorrectedAndEnrolled.flatMap (fun (year,correct,entered) =>
        regionalAmount (affected && year>transfer.year) (correct-entered)),
    escapeInterest (x.missingRequiredReport && x.orderInterest) x.portions,parcelTest x.prorationResolution,
    regionalRow split "Prorate taxes under county resolution.",regionalRow split "Otherwise responsible assessee.",
    regionalRow split "Bona fide purchaser.",regionalRow (split && multiple) "Divide among record owners by holding time.",
    regionalRow split "Assessor identifies record owners and ownership dates for affected year.",
    regionalRow split "Auditor computes in input ownership order." ++ seek (split && shares.isNone) "Check chronological record and lien dates." ++
      (shares.getD []).flatMap (fun a => regionalRow true
        (if a.1==x.currentOwner then "Current share secured with lien." else "Previous share unsecured.") ++ measured true a.2)]⟩
def interveningSale : SubsequentPurchasers :=
  ⟨true,⟨2025,1,1⟩,⟨2026,1,1⟩,⟨2026,11,8⟩,⟨2026,11,8⟩,[⟨2025,10,1⟩],[],true,
    some ⟨2024,3,10⟩,[(2025,700000,400000)],10000,false,[],true,1,[⟨2,⟨2025,10,1⟩⟩],2,36500⟩
theorem purchaser_days_split :
    proratedEscape interveningSale = some [(1,27300),(2,9200)] ∧
    proratedEscape {interveningSale with prorationResolution := false} = none := by decide +kernel

structure DeedOrAbandonment where
  offSecuredDueToLocalTaxDeed : Bool
  declaredDefault : Bool
  redeemedAndDeeded : Bool
  deedInvalidAndCanceled : Bool
  unassessedPre1984Chapter988StateDeed : Bool
  constructionWelfareGranted : Nat
  abandoned : Bool
  completed : Bool
  nonqualifyingPortion : Nat
  deriving Repr, ToJson, FromJson
def lapseRows (src : String) (x : DeedOrAbandonment) : Plan RegionalEffect :=
  let localDeed := x.offSecuredDueToLocalTaxDeed
  let noDefault := localDeed && !x.declaredDefault
  let restored := localDeed && x.redeemedAndDeeded
  let invalid := localDeed && x.deedInvalidAndCanceled
  let exempt := x.constructionWelfareGranted
  let whole := exempt>0 && x.abandoned
  let part := !whole && x.completed && x.nonqualifyingPortion>0 && x.nonqualifyingPortion≤exempt
  match src with
  | "531.7" => ⟨src,[regionalRow (noDefault || restored || invalid) "Deemed escape for each affected year.",
      parcelTest noDefault,parcelTest restored,regionalRow invalid "No 532 limitation."]⟩
  | "532.2" => ⟨src,[regionalRow (whole || part) "Assess escaped 214.2 construction despite 532.",
      regionalAmount whole exempt,regionalAmount part x.nonqualifyingPortion ++
        seek (x.completed && x.nonqualifyingPortion>exempt) "Check portion outside exclusive religious, hospital or charitable use."]⟩
  | _ => ⟨src,[regionalRow x.declaredDefault "Assess on secured roll in assessee's name regardless of sale power.",
      regionalRow x.unassessedPre1984Chapter988StateDeed "Assess as if state deed never issued."]⟩
def offsetExemptCostRows (src : String) (q : Nat × Nat) : Plan RegionalEffect :=
  let debt := q.1-q.2
  ⟨src,[regionalRow (debt>0) "Deduct from next state reimbursement under Government Code 12419.5." ++ regionalAmount (debt>0) debt,
    regionalRow (q.1>0) "Auditor reports all incorrect reimbursed exemptions and resulting escapes to Controller."]⟩
structure AssessorChallenge where
  contraryAssessmentBasedOnInvalidity : Bool
  generalConstruction : Bool
  countyAssesseesLosingSomeExemption : Nat
  upholdingJudgmentFinal : Option Date
  resultingAssessmentNotice : Option Date
  deriving Repr, ToJson, FromJson
def declaratoryAssessorRows (src : String) (q : AssessorChallenge) : Plan RegionalEffect :=
  let sue := q.contraryAssessmentBasedOnInvalidity || (q.generalConstruction && q.countyAssesseesLosingSomeExemption≥5)
  let won := sue && q.upholdingJudgmentFinal.isSome
  let challenged := won && q.resultingAssessmentNotice.isSome
  ⟨src,[regionalRow sue "Bring declaratory action against BOE before assessing. Maximize intervention by affected assessees and assessors.",
    regionalRow won "Correct only under 4831 consistent with judgment despite ordinary time limit." ++
      deadlineOptionRow won (q.upholdingJudgmentFinal.map (plusDays 60)),
    regionalRow challenged "Refund claim may reach any property assessed for that fiscal year despite 5097." ++
      deadlineOptionRow challenged (q.resultingAssessmentNotice.map (plusDays 60))]⟩
end TaxLaw.StateProcedureLaw
