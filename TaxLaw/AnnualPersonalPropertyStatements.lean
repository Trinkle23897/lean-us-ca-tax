import TaxLaw.AssessorRecordRequests
import TaxLaw.DescriptionOrder
import TaxLaw.ReleaseClocks
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive StatementDelivery where
  | office | postal (prepaidAddressed bulk : Bool) (uspsPostmark : Option Date)
  | courier (bonaFideCertification : Option Date)
  | electronic (boeForm assessorSpecified boardApproved countyAccepts : Bool)
  deriving Repr, ToJson, FromJson
structure AnnualStatement where
  lien : Date
  ordinary : EscapeRoll.Statement
  channel : StatementDelivery
  closed : List Date
  signed : Bool
  corporate : Bool
  officerOrBoardWrittenDesignee : Bool
  declaredUnderPerjury : Bool
  erroneous : Bool
  rejected : Bool
  amendmentReceived : Option Date
  deliberateError : Bool
  amendmentMeetsRequirements : Bool
  extractionIndustry : Bool
  assessorInformationRequested : Bool
  delayAffectsFiling : Bool
  businessDaysUnavailableAfterFebruary28 : Nat
  bankLeasesToNonbank : Bool
  managerAfter1162Notice : Bool
  carrierAfter1153_5Notice : Bool
  informationRequiredForAssessment : Bool
  thirdPartyConstructionByOwner : Bool
  writtenRequestReceived : Option Date
  recordsDigitized : Bool
  hearing : HearingDisclosure
  securedRoll : Bool
  asOf : Date
  afterFive : Bool
  deriving Repr, ToJson, FromJson
def propertyAuthentication : StatementDelivery → Bool
  | .electronic a b c d => a && b && c && d
  | _ => false
def annualSignature (x : AnnualStatement) :=
  if let .electronic .. := x.channel then propertyAuthentication x.channel
  else x.signed && x.declaredUnderPerjury && (!x.corporate || x.officerOrBoardWrittenDesignee)
def postalStamp : StatementDelivery → Option Date
  | .postal true _ mark => mark
  | _ => none
def dispatchStamp (ch : StatementDelivery) :=
  if let .courier certificate := ch then certificate else postalStamp ch
def propertyReturnDay (x : AnnualStatement) : Option Date := do
  guard (annualSignature x && !(x.erroneous && x.rejected))
  let d ← dispatchStamp x.channel <|> x.ordinary.filingDate
  guard (d.valid && x.lien.stamp≤d.stamp && d.stamp≤x.asOf.stamp)
  return d
def extractedExtension (x : AnnualStatement) :=
  if x.extractionIndustry && x.assessorInformationRequested && x.delayAffectsFiling
    then x.businessDaysUnavailableAfterFebruary28 else 0
def statementEnd (x : AnnualStatement) : Option Date := do
  let y := x.lien.year
  let april := Date.mk y 4 1
  let n := extractedExtension x
  if n == 0 then return ← Returns.following april x.closed
  let cap ← Returns.following ⟨y,6,1⟩ x.closed
  -- At most 61 business days from April 1 through the first business day on or after June 1.
  if n≥61 then return cap
  let d ← TraderRights.businessAfter april n x.closed
  return if d.stamp≤cap.stamp then d else cap
def lastMailDay (x : AnnualStatement) := Returns.following ⟨x.lien.year,5,7⟩ x.closed
def penaltyStartLimit (x : AnnualStatement) : Option Date := do
  let may := Date.mk x.lien.year 5 7
  let noCharge := if (postalStamp x.channel).isSome then lastMailDay x else some may
  let endDate ← statementEnd x
  return OwnerRedemption.laterDate endDate (← noCharge)
def annualPropertyRequired (x : AnnualStatement) :=
  EscapeRoll.mustFile x.ordinary || x.managerAfter1162Notice || x.carrierAfter1153_5Notice
def annualFiledBy (x : AnnualStatement) (d : Option Date) :=
  let byFive := (dispatchStamp x.channel).isSome || x.ordinary.legallyByFive
  let filing := {x.ordinary with filingDate := propertyReturnDay x, legallyByFive := byFive}
  d.any (fun limit => EscapeRoll.byLimit filing limit.stamp)
def annualDefault (x : AnnualStatement) :=
  let d := penaltyStartLimit x
  let expired := d.any (fun a => a.stamp<x.asOf.stamp || (a.stamp==x.asOf.stamp && x.afterFive))
  annualPropertyRequired x && expired && !annualFiledBy x d
def amendmentPossible (x : AnnualStatement) :=
  annualPropertyRequired x && !x.deliberateError && x.amendmentMeetsRequirements &&
    x.amendmentReceived.any (fun a => a.valid && a.stamp≤x.lien.year*10000+531 &&
      (propertyReturnDay x).any (fun f => f.stamp≤a.stamp))
def propertyStatementRows (src : String) (x : AnnualStatement) : Plan RegionalEffect :=
  let needed := annualPropertyRequired x
  let s := x.ordinary
  let late := annualDefault x
  let may := late && s.timelyWrittenApplication && s.beyondControlReasonableCauseCareWithoutWillfulNeglectAccepted
  let relief := may && s.reliefOrdered
  let charge := (late && !relief) || s.affidavitSeparatelyRequiredAndNotMade
  let cost := 10*s.unreportedTangibleAssessmentDollars
  if src == "463" then
    ⟨src,[seek (needed && (penaltyStartLimit x).isNone) "Verify extensions and office calendar." ++
        regionalRow charge "Add to current assessed value." ++ regionalAmount charge cost,
      regionalRow (charge && x.securedRoll) "Assessor mails notice to recorded assessee address.",
      regionalRow may "Board may abate the filing penalty.",
      regionalRow relief "Cancel or refund abated penalty as erroneous tax."]⟩
  else
    let mail := (postalStamp x.channel).isSome
    let bulk := if let .postal true true _ := x.channel then true else false
    let requested := x.informationRequiredForAssessment
    let written := requested && x.writtenRequestReceived.isSome
    let builder := written && x.thirdPartyConstructionByOwner
    let extract := x.extractionIndustry && x.assessorInformationRequested
    let safe := amendmentPossible x && annualFiledBy x (penaltyStartLimit x) &&
      x.amendmentReceived.any (fun d => d.stamp<x.lien.year*10000+531)
    let fleet := x.managerAfter1162Notice
    let carrier := x.carrierAfter1153_5Notice
    ⟨src,[regionalRow needed "Signed annual property statement required. Assessment valid despite failure to request or secure it.",
      startsOn needed x.lien ++ deadlineOptionRow needed (statementEnd x) ++
        regionalRow needed "Declare under perjury. Due by 5 p.m. Later penalty cutoff follows." ++
        deadlineOptionRow needed (penaltyStartLimit x) ++ regionalRow late "Filing default under 463.",
      parcelTest mail,regionalRow mail "USPS date of delivery postmark.",parcelTest (mail && bulk),
      regionalRow (dispatchStamp x.channel).isSome "Envelope marking or bona fide courier certification controls." ++
        startsOn (propertyReturnDay x).isSome ((propertyReturnDay x).getD x.lien),
      regionalRow true "Includes chartered jurisdictions.",
      regionalRow requested "Allow examination of own property records and other personalty on controlled premises. Include acquisition, development, construction and rents.",
      regionalRow written (if x.recordsDigitized then "Mail or send electronically. Examination retained." else "Mail. Examination retained."),
      regionalRow written "Transmit within reasonable time.",parcelTest x.thirdPartyConstructionByOwner,
      deadlineOptionRow builder (x.writtenRequestReceived.map (California.Statute.plusDays 45)) ++
        regionalRow builder "All records including third-party consideration and supplemental or off-contract work.",
      parcelTest (x.corporate && annualSignature x),
      regionalRow x.bankLeasesToNonbank "Owner financial institution submits statement.",
      regionalRow x.erroneous "Assessor may refuse.",disclosureExtension requested x.hearing,
      dueOn needed ⟨x.lien.year,5,31⟩ ++ regionalRow (amendmentPossible x) "Accept correction." ++
        regionalRow safe "Earlier receipt with timely original protected from 463.",
      dueOn extract ⟨x.lien.year,2,28⟩ ++ regionalRow extract "Necessary information by mail or at office." ++
        deadlineOptionRow (extractedExtension x>0) (statementEnd x),
      regionalRow (propertyAuthentication x.channel) "Electronic authentication substitutes for signature and perjury.",
      regionalRow fleet "One signed California situs fleet statement to lead county.",regionalRow fleet "Segregate data by airport.",
      regionalRow carrier "One signed statement to lead county for personalty and fixtures at all airports.",
      regionalRow carrier "May combine California situs certificated aircraft schedule.",
      regionalRow carrier "Report statewide flight data by county and airport to lead county."]⟩
def delayedPostmark : AnnualStatement :=
  ⟨⟨2025,1,1⟩,{EscapeRoll.nearLimit 10 false with ordinaryNoExtensionAndDeemedDatesConfirmed := false},
   .postal true true (some ⟨2025,5,8⟩),[⟨2025,5,7⟩],true,false,false,true,false,false,none,false,true,
   false,false,false,0,false,false,false,true,false,none,false,⟨false,false,false,0,none⟩,true,⟨2025,5,12⟩,true⟩
theorem holiday_postmark_saved :
    annualDefault delayedPostmark = false ∧
    annualDefault {delayedPostmark with channel := .office} = true ∧
    statementEnd {delayedPostmark with
      extractionIndustry := true, assessorInformationRequested := true,
      delayAffectsFiling := true, businessDaysUnavailableAfterFebruary28 := 72} = some ⟨2025,6,2⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
