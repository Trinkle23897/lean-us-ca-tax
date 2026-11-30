import TaxLaw.FiniteTaxReference
import TaxLaw.DistrictAction
import TaxLaw.ImmediateReview
import TaxLaw.EmergencyCollections

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive DistrictMatter where
  | enforcement | summons | injury | quietTitle
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ConductFinding where
  | none | penalty | professional | guaranteed | deceptive | prohibitedShelter | treasury330
  deriving Repr, DecidableEq, ToJson, FromJson

inductive RestraintPurpose where
  | other | assessment | transferee | fiduciary
  deriving Repr, DecidableEq, ToJson, FromJson

deriving instance Repr, ToJson, FromJson for Proceedings.GovernmentSuit
deriving instance Repr, ToJson, FromJson for Proceedings.Injunction
deriving instance Repr, ToJson, FromJson for Proceedings.StatutoryStay
structure DistrictPetition where
  matter : DistrictMatter
  statutoryFacts : Bool
  properDistrict : Bool
  deriving Repr, ToJson, FromJson

structure EnforceAction where
  suit : Proceedings.GovernmentSuit
  joinedNotified : Bool
  provenClaim : Bool
  receiverRequested : Bool
  publicInterestCertified : Bool
  firstLien : Bool
  lien : Nat
  expenses : Nat
  deriving Repr, ToJson, FromJson

structure ProfessionalMisconduct where
  facts : Proceedings.Injunction
  finding : ConductFinding
  preparer : Bool
  citizenOrResidentOutsideDistricts : Bool
  deriving Repr, ToJson, FromJson

structure PoliticalInjunction where
  requested501c3 : Bool
  warned : Bool
  personalFlagrancy : Bool
  personalRelief : Bool
  clearFlagrancy : Bool
  clearRelief : Bool
  deriving Repr, ToJson, FromJson

structure RestraintCase where
  purpose : RestraintPurpose
  exceptionRule : Option Proceedings.StatutoryStay
  deriving Repr, ToJson, FromJson

structure PublicRecovery where
  taxRecovery : Bool
  officialDuty : Bool
  recovered : Nat
  costs : Nat
  deriving Repr, ToJson, FromJson

def preparer7407 (x : ProfessionalMisconduct) :=
  x.preparer && Proceedings.specified x.facts &&
    [ConductFinding.penalty,.professional,.guaranteed,.deceptive].contains x.finding
def promoter7408 (x : ProfessionalMisconduct) :=
  Proceedings.specified x.facts && (x.finding == .prohibitedShelter || x.finding == .treasury330)
def authorizedPoliticalSuit (x : PoliticalInjunction) :=
  x.requested501c3 && x.warned && x.personalFlagrancy && x.personalRelief
structure RapidProceeding where
  action : EmergencyAssessment
  earlyLevy : Bool
  administrative : Disputes.Rapid
  closedDC : List California.Date
  properDistrict : Bool := true
  earlierTaxCourtCaseOverlaps : Bool := false
  commenced : Option California.Date := none
  served : Option California.Date := none
  additionalDaysGranted : Nat := 0
  adverseReasonablenessOrAmount : Bool := false
  transferInterestOfJustice : Bool := false
  deriving Repr, ToJson, FromJson
structure RapidHearing where
  permitted : Bool
  reasonsDue : California.Date
  requestThrough : California.Date
  fileThrough : California.Date
  timely : Bool
  taxCourtConcurrent : Bool
  decideBy : Option California.Date
  remedy : Bool
  deriving Repr, DecidableEq, ToJson
def hearing7429 (x : RapidProceeding) : Option RapidHearing := do
  let q := x.administrative
  guard (q.actionOrStateNotice.valid && q.administrativeRequest.valid &&
    q.writtenReasonsFurnished.all California.Date.valid && q.administrativeNotice.all California.Date.valid &&
    x.commenced.all California.Date.valid && x.served.all California.Date.valid &&
    x.additionalDaysGranted ≤ 40 && (x.earlyLevy || x.action.day == q.actionOrStateNotice))
  let approved := if x.earlyLevy then x.action.chiefCounselWriting else
    [ImmediateGround.termination,.political,.jeopardy,.otherTax].contains x.action.kind && accelerated x.action
  let plus (days : Nat) (d : California.Date) := Returns.following (California.Statute.plusDays days d) x.closedDC
  let reasons ← plus 5 q.actionOrStateNotice
  let deadline ← plus 30 (Procedure.later reasons q.writtenReasonsFurnished)
  let base := (Disputes.urgentDates true q).judicialUSOrAppealCAOpens
  let last ← plus 90 base
  let timely := q.actionOrStateNotice.stamp ≤ q.administrativeRequest.stamp &&
    q.administrativeRequest.stamp ≤ deadline.stamp &&
    x.commenced.any (fun d => base.stamp ≤ d.stamp && d.stamp ≤ last.stamp)
  let decision := x.commenced.bind (fun d => x.served.bind (fun served => do
    guard (d.stamp ≤ served.stamp)
    let serveBy ← plus 5 d
    plus (20+x.additionalDaysGranted) (if serveBy.stamp < served.stamp then served else d)))
  return ⟨approved,reasons,deadline,last,timely,x.earlierTaxCourtCaseOverlaps,decision,
    timely && x.adverseReasonablenessOrAmount && (x.earlierTaxCourtCaseOverlaps || x.properDistrict)⟩
inductive DistrictResponse where
  | ref (source : String)
  | access (hasJurisdiction : Bool)
  | enforce (authorized sale receiver equitable : Bool) (maxUSBid : Nat)
  | professional (mayEnjoin mayBarPractice deemDC : Bool)
  | political (maySue mayEnjoin : Bool)
  | prohibited (bar : Bool)
  | reimburse (dollars : Nat)
  | review (terms : Option RapidHearing)
  deriving Repr, DecidableEq, ToJson
def heardPromptly : RapidProceeding :=
  { action := expedite .jeopardy, earlyLevy := false,
    administrative := ⟨⟨2025,9,30⟩,some ⟨2025,10,3⟩,⟨2025,10,17⟩,some ⟨2025,10,30⟩,0,true⟩,
    closedDC := [],commenced := some ⟨2025,11,3⟩,served := some ⟨2025,11,12⟩}
def recurringConduct : ProfessionalMisconduct := ⟨⟨true,true,true,true,true⟩,.guaranteed,true,false⟩

def districtMatterValue (x : DistrictPetition) : DistrictResponse :=
  .access (x.statutoryFacts && x.properDistrict)

def districtLienValue (x : EnforceAction) : DistrictResponse :=
  let may := Proceedings.mayPursueLien x.suit
  let sale := may && x.joinedNotified && x.provenClaim
  .enforce may sale (may && x.receiverRequested) (may && x.publicInterestCertified)
    (if sale && x.firstLien then x.lien+x.expenses else 0)

def preparerInjunctionValue (x : ProfessionalMisconduct) : DistrictResponse :=
  .professional (preparer7407 x) (preparer7407 x && x.facts.repeatedOrContinuous && x.facts.lesserOrderInsufficient) false

def promoterInjunctionValue (x : ProfessionalMisconduct) : DistrictResponse :=
  .professional (promoter7408 x) false x.citizenOrResidentOutsideDistricts

def politicalInjunctionValue (x : PoliticalInjunction) : DistrictResponse :=
  .political (authorizedPoliticalSuit x) (authorizedPoliticalSuit x && x.clearFlagrancy && x.clearRelief)

def enforcementVenueValue (x : Fin 3) : DistrictResponse :=
  .ref (["chapter 64","1396 of Title 28 of the United States Code","1395 of Title 28 of the United States Code"][x.val]?.getD "")

def restraintBarValue (x : RestraintCase) : DistrictResponse :=
  .prohibited (Proceedings.generalBar (x.purpose == .assessment) x.exceptionRule ||
    x.purpose == .transferee || x.purpose == .fiduciary)

def officialRefundValue (x : PublicRecovery) : DistrictResponse :=
  .reimburse (if x.taxRecovery || x.officialDuty then x.recovered+x.costs else 0)

def immediateJudicialReviewValue (x : RapidProceeding) : DistrictResponse :=
  .review (hearing7429 x)

def actionLinksValue (x : Fin 9) : DistrictResponse :=
  .ref (["505 of title 11 of the United States Code","523 of such title 11","545 and 724 of such title 11","1328 of such title 11","2410 of Title 28 of the United States Code","3713(a) of title 31 , United States Code","2411(a) of Title 28 of the United States Code","7482","2463 of Title 28 of the United States Code"][x.val]?.getD "")


theorem urgent_written_approval :
    accelerated {expedite .jeopardy with chiefCounselWriting := false} = false :=
  by decide +kernel
theorem late_service_moves_judicial_clock :
    ((hearing7429 heardPromptly).bind (·.decideBy)) = some ⟨2025,12,2⟩ ∧
    hearing7429 {heardPromptly with additionalDaysGranted := 41} = none :=
  by decide +kernel

def districtMatterRows (x : DistrictPetition) : TradeRows :=
  let kind (a : DistrictMatter) := x.statutoryFacts && x.properDistrict && x.matter == a

  [[traceIf (kind .enforcement) "Necessary or appropriate cumulative enforcement orders"],
   [traceIf (kind .summons) "District of residence or where found"],
   [traceIf (kind .injury) "Injured officer or agent, district of defendant"],
   [checkIf false "Repealed"],
   [traceIf (kind .quietTitle) "Federal title from lien enforcement"],
   [checkIf true "28 USC §1340"]]

def districtLienRows (x : EnforceAction) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let may := Proceedings.mayPursueLien x.suit

  [[ok may],
   [traceIf may "Join all lienholders and claimants"],
   [valueIf (may && x.joinedNotified && x.provenClaim && x.firstLien) (x.lien+x.expenses)],
   [ok (may && (x.receiverRequested || x.publicInterestCertified))]]

def preparerInjunctionRows (x : ProfessionalMisconduct) : TradeRows :=
  let q := x.facts
  let ok (b : Bool) := traceIf b "Applies"

  [[traceIf (x.preparer && q.secretaryRequested) "District of preparer residence, principal business or taxpayer residence"],
   [ok q.properSuitAndCoveredConductFoundByCourt],
   [ok x.preparer],
   [ok (x.finding == .penalty)],
   [ok (x.finding == .professional)],
   [ok (x.finding == .guaranteed)],
   [ok (x.finding == .deceptive)],
   [ok q.appropriateToPreventRecurrence],
   [ok (preparer7407 x), traceIf (preparer7407 x && q.repeatedOrContinuous && q.lesserOrderInsufficient) "May prohibit acting as preparer"]]

def promoterInjunctionRows (x : ProfessionalMisconduct) : TradeRows :=
  let q := x.facts
  let ok (b : Bool) := traceIf b "Applies"

  [[ok q.secretaryRequested],
   [ok q.properSuitAndCoveredConductFoundByCourt],
   [ok q.properSuitAndCoveredConductFoundByCourt],
   [ok q.appropriateToPreventRecurrence],
   [traceIf (promoter7408 x) "Enjoin conduct or other penalty activity"],
   [ok (x.finding == .prohibitedShelter || x.finding == .treasury330)],
   [ok (x.finding == .prohibitedShelter)],
   [ok (x.finding == .treasury330)],
   [traceIf x.citizenOrResidentOutsideDistricts "District of Columbia"]]

def politicalInjunctionRows (x : PoliticalInjunction) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"

  [[ok (authorizedPoliticalSuit x)],
   [ok (authorizedPoliticalSuit x)],
   [ok x.warned],
   [ok (x.personalFlagrancy && x.personalRelief)],
   [ok x.personalFlagrancy],
   [ok x.personalRelief],
   [ok (x.clearFlagrancy && x.clearRelief)],
   [ok x.clearFlagrancy],
   [ok x.clearRelief],
   [traceIf (authorizedPoliticalSuit x && x.clearFlagrancy && x.clearRelief) "Enjoin and preserve charitable assets"],
   [checkIf true "§4955"]]

def enforcementVenueRows (x : Fin 3) : TradeRows :=


  [[checkIf (x.val == 0) "chapter 64"],
   [checkIf (x.val == 1) "1396 of Title 28 of the United States Code"],
   [checkIf (x.val == 2) "1395 of Title 28 of the United States Code"]]

def restraintBarRows (x : RestraintCase) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"

  [[ok (Proceedings.generalBar (x.purpose == .assessment) x.exceptionRule)],
   [ok (x.purpose == .transferee || x.purpose == .fiduciary)],
   [ok (x.purpose == .transferee)],
   [ok (x.purpose == .fiduciary)]]

def officialRefundRows (x : PublicRecovery) : TradeRows :=


  [[checkIf (x.taxRecovery || x.officialDuty) "Repayment regulations"],
   [valueIf x.taxRecovery (x.recovered+x.costs)],
   [valueIf x.officialDuty (x.recovered+x.costs)]]

def immediateJudicialReviewRows (x : RapidProceeding) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let t := hearing7429 x
  let a := x.administrative
  let day (d : Option California.Date) := dateIf d.isSome (d.getD a.actionOrStateNotice)

  List.flatten
    [[[ok (t.any (·.permitted))],
      [day (t.map (·.reasonsDue))],
      [day (t.map (·.requestThrough))],
      [day a.administrativeNotice],
      [checkIf (!x.earlyLevy) "Reasonableness of assessment"],
      [checkIf (!x.earlyLevy) "Reasonableness of assessment"],
      [checkIf (!x.earlyLevy) "Appropriate amount"],
      [checkIf x.earlyLevy "Reasonableness of levy"],
      [day (t.map (·.fileThrough))],
      [day a.administrativeNotice],
      [dateIf true (California.Statute.plusDays 16 a.administrativeRequest)],
      [ok (t.any (·.timely))],
      [ok x.properDistrict],
      [ok x.earlierTaxCourtCaseOverlaps],
      [day (t.bind (·.decideBy))]],
     List.replicate 3 [ok (!x.earlyLevy && x.adverseReasonablenessOrAmount)],
     [[ok (x.earlyLevy && x.adverseReasonablenessOrAmount)],
      [day x.served],
      [traceIf (t.any (·.remedy)) "Release, abate, redetermine or grant other relief"],
      [countIf (x.additionalDaysGranted ≤ 40) x.additionalDaysGranted],
      [checkIf true "Weekends and DC holidays"],
      [checkIf x.properDistrict "28 USC §1402(a)"],
      [traceIf (!x.earlierTaxCourtCaseOverlaps && x.transferInterestOfJustice) "Transfer with original filing date"],
      [traceIf (t.any (·.timely)) "Final determination"],
      [traceIf true "Secretary proves reasonable action"],
      [traceIf (!x.earlyLevy) "Written support by Secretary. Taxpayer bears amount issue."]]]

def actionLinksRows (x : Fin 9) : TradeRows :=


  [[checkIf (x.val == 0) "505 of title 11 of the United States Code"],
   [checkIf (x.val == 1) "523 of such title 11"],
   [checkIf (x.val == 2) "545 and 724 of such title 11"],
   [checkIf (x.val == 3) "1328 of such title 11"],
   [checkIf (x.val == 4) "2410 of Title 28 of the United States Code"],
   [checkIf (x.val == 5) "3713(a) of title 31 , United States Code"],
   [checkIf (x.val == 6) "2411(a) of Title 28 of the United States Code"],
   [checkIf (x.val == 7) "7482"],
   [checkIf (x.val == 8) "2463 of Title 28 of the United States Code"]]

inductive DistrictRemediesQuestion where
  | districtMatter (facts : DistrictPetition)
  | districtLien (facts : EnforceAction)
  | preparerInjunction (facts : ProfessionalMisconduct)
  | promoterInjunction (facts : ProfessionalMisconduct)
  | politicalInjunction (facts : PoliticalInjunction)
  | enforcementVenue (facts : Fin 3)
  | restraintBar (facts : RestraintCase)
  | officialRefund (facts : PublicRecovery)
  | immediateJudicialReview (facts : RapidProceeding)
  | actionLinks (facts : Fin 9)
  deriving Repr, ToJson, FromJson

def districtRemediesPlan : DistrictRemediesQuestion → Plan TradeEffect
  | .districtMatter x => ⟨"US:7402",districtMatterRows x⟩
  | .districtLien x => ⟨"US:7403",districtLienRows x⟩
  | .preparerInjunction x => ⟨"US:7407",preparerInjunctionRows x⟩
  | .promoterInjunction x => ⟨"US:7408",promoterInjunctionRows x⟩
  | .politicalInjunction x => ⟨"US:7409",politicalInjunctionRows x⟩
  | .enforcementVenue x => ⟨"US:7410",enforcementVenueRows x⟩
  | .restraintBar x => ⟨"US:7421",restraintBarRows x⟩
  | .officialRefund x => ⟨"US:7423",officialRefundRows x⟩
  | .immediateJudicialReview x => ⟨"US:7429",immediateJudicialReviewRows x⟩
  | .actionLinks x => ⟨"US:7437",actionLinksRows x⟩

abbrev districtRemediesRule := readPlan districtRemediesPlan
theorem districtRemedies_cases (k : String) (x : DistrictRemediesQuestion) (v : Judgments TradeEffect) :
    resolve (districtRemediesRule k) x = some v ↔ permits (districtRemediesRule k) x v :=
  prescribed_effect _ _ _

def districtRemediesAnswer (x : DistrictRemediesQuestion) :=
  some (match x with
    | .districtMatter q => districtMatterValue q
    | .districtLien q => districtLienValue q
    | .preparerInjunction q => preparerInjunctionValue q
    | .promoterInjunction q => promoterInjunctionValue q
    | .politicalInjunction q => politicalInjunctionValue q
    | .enforcementVenue q => enforcementVenueValue q
    | .restraintBar q => restraintBarValue q
    | .officialRefund q => officialRefundValue q
    | .immediateJudicialReview q => immediateJudicialReviewValue q
    | .actionLinks q => actionLinksValue q)

def districtRemediesCalcRule (k : String) (x : DistrictRemediesQuestion) : Option (Resolution DistrictResponse) := do
  let ok : Bool := match x with
    | .districtMatter _ => k == "US:7402"
    | .districtLien _ => k == "US:7403"
    | .preparerInjunction _ => k == "US:7407"
    | .promoterInjunction _ => k == "US:7408"
    | .politicalInjunction _ => k == "US:7409"
    | .enforcementVenue _ => k == "US:7410"
    | .restraintBar _ => k == "US:7421"
    | .officialRefund _ => k == "US:7423"
    | .immediateJudicialReview _ => k == "US:7429"
    | .actionLinks _ => k == "US:7437"
  guard ok
  let r ← districtRemediesAnswer x
  return .onlyWhen true r r

theorem districtRemediesCalc_exact (k : String) (x : DistrictRemediesQuestion) (r : DistrictResponse) :
    resolve (districtRemediesCalcRule k) x = some r ↔ permits (districtRemediesCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
