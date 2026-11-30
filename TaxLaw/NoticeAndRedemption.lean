import TaxLaw.CountyHearingEvidence

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

structure PublicationEvidence where
  publicationComplete : Bool
  trueCopyAndAffixedAffidavit : Bool
  mannerShown : Bool
  inNewspaper : Bool
  newspaperNamePlaceAndEveryAppearance : Bool
  postingPlaces : Bool
  filed : Option Date
  asOf : Date
  deriving Repr, ToJson, FromJson

def filingDetails (p : PublicationEvidence) :=
  p.trueCopyAndAffixedAffidavit && p.mannerShown &&
    if p.inNewspaper then p.newspaperNamePlaceAndEveryAppearance else p.postingPlaces
def mayDestroyPaper (p : PublicationEvidence) :=
  p.asOf.valid && p.filed.any fun d => d.valid && p.asOf.stamp > (Procedure.months d 84).stamp
def publicationLines (p : PublicationEvidence) : List EstimateLine :=
  let a := p.publicationComplete
  let submitted := p.filed.any (fun d => d.valid && p.asOf.valid && d.stamp ≤ p.asOf.stamp)
  [taxLine a "Tax collector must file the copy and affidavit immediately with the county recorder." ++
     taxLine (a && submitted && filingDetails p) "Affidavit is prima facie evidence of its stated facts.",
   taxLine (a && p.trueCopyAndAffixedAffidavit) "Affixed to a true copy.",
   taxLine (a && p.mannerShown) "Manner of publication stated.",
   taxLine (a && p.inNewspaper && p.newspaperNamePlaceAndEveryAppearance) "Newspaper, publication place and all dates shown.",
   taxLine (a && !p.inNewspaper && p.postingPlaces) "Posting locations shown.",
   taxLine (mayDestroyPaper p) "Recorder may destroy publication and affidavit."]

structure JuneRoll where
  year : Nat
  separatelyValuedSecured : Bool
  holidaysAndNextDayOrdinanceClosures : List Date
  closingMinute : Nat
  receipt : Secured.Received
  deriving Repr, ToJson, FromJson
def juneCutoff (x : JuneRoll) : Option Secured.Moment := do
  guard (x.separatelyValuedSecured && x.closingMinute < 1440 && x.holidaysAndNextDayOrdinanceClosures.all Date.valid)
  let d ← Returns.following ⟨x.year,6,30⟩ x.holidaysAndNextDayOrdinanceClosures
  return ⟨d,x.closingMinute⟩
def inTime3437 (p : Secured.Received) (deadline : Secured.Moment) : Bool :=
  match p with
  | .notByDeadline => false
  | .acceptedAt moment => moment.day.valid && moment.minute < 1440 && moment.value ≤ deadline.value
  | .deemedDate2512 d => d.valid && d.stamp ≤ deadline.day.stamp
def lastJuneLine (x : JuneRoll) : List EstimateLine :=
  let cutoff := juneCutoff x
  [quarterDate cutoff.isSome ((cutoff.map (·.day)).getD ⟨x.year,6,30⟩) ++
   taxLine (cutoff.any (inTime3437 x.receipt)) "Timely through close of business. No redemption penalty attaches." ++
   missingEstimate (x.separatelyValuedSecured && cutoff.isNone) "Verify the office closing time, holidays and next day."]

structure SalePublicationCost where
  saleUnderThisChapter : Bool
  boardEstimateCents : Nat
  publicationCostCents : Nat
  deriving Repr, ToJson, FromJson
def cheaperNotice (v : SalePublicationCost) :=
  v.saleUnderThisChapter && v.boardEstimateCents < v.publicationCostCents
def publicationChoice (district : Bool) (v : SalePublicationCost) : List EstimateLine :=
  [taxLine (cheaperNotice v)
    (if district then "May publish as for a county seat or public notice district without a newspaper."
     else "May publish as for a county without a newspaper.")]

structure RedemptionRecord where
  originalCreated : Date
  asOf : Date
  approvedByOrder : Bool
  permanentSubstituteCertified26205 : Bool
  guaranteedThrough : Date
  deriving Repr, ToJson, FromJson
def retentionLine (p : RedemptionRecord) : List EstimateLine :=
  let untilDay := Procedure.months p.originalCreated 144
  let a := p.asOf.valid && p.originalCreated.valid && p.originalCreated.stamp ≤ p.asOf.stamp
  let certified := a && p.permanentSubstituteCertified26205 && p.guaranteedThrough.valid &&
    untilDay.stamp ≤ p.guaranteedThrough.stamp
  [quarterDate a untilDay ++
   taxLine (certified && p.approvedByOrder) "Collector may destroy the original redemption certificate." ++
   taxLine (certified && untilDay.stamp < p.asOf.stamp) "Substitute media may be destroyed after the retention period."]

inductive RegistrationEvent where
  | original (registered : Date)
  | renewed (expiration : Date)
  deriving Repr, ToJson, FromJson
structure LocalVehicleFee where
  adoptedUnderThisPart : Bool
  adoption : Date
  tested : RegistrationEvent
  deriving Repr, ToJson, FromJson
def startsFee (x : LocalVehicleFee) : Date := ⟨x.adoption.year+1,1,1⟩
def feeEvent : RegistrationEvent → Date
  | .original d | .renewed d => d
def firstSurcharge (x : LocalVehicleFee) : List EstimateLine :=
  let ok := x.adoptedUnderThisPart && x.adoption.valid
  let d := feeEvent x.tested
  [quarterDate ok (startsFee x) ++
   taxLine (ok && d.valid && (startsFee x).stamp ≤ d.stamp) "Local vehicle license fee surcharge applies."]

def twoDayAppearance : ReductionWitness :=
  ⟨true,.sacramentoExecutiveDirectorOffice,2,40000,31000,true,true,35000,false,false⟩
def postedCopy : PublicationEvidence := ⟨true,true,true,false,false,true,some ⟨2018,6,1⟩,⟨2025,6,1⟩⟩
def taxOfficeClosing : JuneRoll :=
  ⟨2024,true,[⟨2024,7,1⟩],1020,.acceptedAt ⟨⟨2024,7,2⟩,1020⟩⟩
theorem office_closing_and_retention :
    (juneCutoff taxOfficeClosing).any (inTime3437 taxOfficeClosing.receipt) = true ∧
    (juneCutoff taxOfficeClosing).any (inTime3437 (.acceptedAt ⟨⟨2024,7,2⟩,1021⟩)) = false ∧
    mayDestroyPaper postedCopy = false ∧ mayDestroyPaper {postedCopy with asOf := ⟨2025,6,2⟩} = true :=
  by decide +kernel
end TaxLaw.IncomeDeductionsLaw
