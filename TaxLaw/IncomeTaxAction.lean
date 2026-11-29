import TaxLaw.RefundReview
namespace TaxLaw.ReleaseRefund
open SourceReading Procedure Merchants Lean
def courtCollection : Article "CA:19371" :=
  ⟨onFacts (fun q : Date × Date × Bool × Nat =>
    let (fixed,action,statutoryLienActive,unpaidCovered) := q
    unpaidCovered>0 && (statutoryLienActive || withinMonths fixed 120 action))⟩
def prosecute : Article "CA:19372" :=
  ⟨onFacts (fun orderedWithConsent : Bool =>
     ("AG or FTB counsel",if orderedWithConsent then "As ordered" else "Sacramento County"))⟩
def delinquency : Article "CA:19374" :=
  ⟨direct (fun agencyCertificate : Bool => agencyCertificate)
      (fun _ => "Prima facie evidence of levy, delinquency and compliance.")⟩
def overseas : Article "CA:19375" :=
  ⟨direct (fun competentUSOrForeignCourt : Bool => competentUSOrForeignCourt)
     (fun _ => "May sue for people of California by AG or FTB counsel.")⟩
def externalService : Article "CA:19376" :=
  ⟨direct (fun q : Bool × Nat × Nat => q.1)
     (fun (_outsideCAContract,originalDebt,compensation) => ("Maximum with addition",originalDebt+compensation))⟩
def collectionContract : Article "CA:19377" :=
  ⟨direct (fun q : Bool × Nat => !q.1)
    (fun (_netDisplacement,delinquent) => (delinquent,"May contract. Consideration excluded."))⟩
inductive Place where
  | sacramento | losAngeles | sanFrancisco | elsewhere
  deriving DecidableEq,Repr,ToJson,FromJson
structure ResidenceAction where
  individualDeficiencyForAllegedResidenceProtestedAndAppealed : Bool
  finalAdministrativeAction : Date
  filedOn : Option Date
  venue : Place
  sameGroundsSuperiorCourtAgainstFTB : Bool
  stillPending : Bool
  taxBasedSolelyOnResidence : Bool
  jeopardy : Bool
  today : Date
  deriving Repr,ToJson,FromJson
def authorized (x : ResidenceAction) :=
  x.individualDeficiencyForAllegedResidenceProtestedAndAppealed &&
  x.filedOn.any (submitted x.finalAdministrativeAction 60) && x.venue != .elsewhere &&
    x.sameGroundsSuperiorCourtAgainstFTB
def protection (x : ResidenceAction) :=
  x.individualDeficiencyForAllegedResidenceProtestedAndAppealed && x.taxBasedSolelyOnResidence &&
  !x.jeopardy && (x.today.stamp < (days 60 x.finalAdministrativeAction).stamp ||
     (authorized x && x.stillPending))
def residence : Article "CA:19381" :=
  ⟨onFacts (fun x => ("General anti-injunction rule", authorized x,protection x))⟩
theorem source_based (x : ResidenceAction) (h : x.taxBasedSolelyOnResidence = false) :
     protection x = false := by simp [protection,h]
structure Bar where
  nominalThrough : Date
  authorizedOnFacts : Bool
  ordinaryCollectionBlockedHere : Bool
  deriving DecidableEq,Repr,ToJson
def afterAppeal (x : ResidenceAction) : Except String Bar := do
  let endDay := days 60 x.finalAdministrativeAction
  if !x.today.valid || !x.finalAdministrativeAction.valid || x.finalAdministrativeAction.year<2026 ||
    x.today.stamp<x.finalAdministrativeAction.stamp || x.today==endDay ||
    x.filedOn.any (fun d => !d.valid || d.stamp>x.today.stamp) || (x.filedOn.isNone && x.stillPending) then
    throw "Review timing. Use final administrative action for a 2025 assessment. Collection on day 60 excluded."
  return ⟨endDay,authorized x,protection x⟩
def residenceOnly (sole jeopardy : Bool) (n : Nat) : ResidenceAction :=
   let start : Date := ⟨2028,4,6⟩
   ⟨true,start,some (days n start),.sanFrancisco,true,true,sole,jeopardy,days 100 start⟩
def constructive : Article "CA:19383" :=
  ⟨onFacts (fun creditAllowedInSatisfaction : Date => ("Deemed payment for refund suit",creditAllowedInSatisfaction))⟩
def serveFTB : Article "CA:19387" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (complaintAndSummonsToFTBOrExecutive,additionalCopy) := q
    (complaintAndSummonsToFTBOrExecutive,additionalCopy,"Additional requirement is nonjurisdictional."))⟩
def venue : Article "CA:19388" :=
  ⟨onFacts (fun filedAndTriedWhereAGKeepsOffice : Bool => filedAndTriedWhereAGKeepsOffice)⟩
def defend : Article "CA:19389" :=
  ⟨direct (fun actionAgainstFTB : Bool => actionAgainstFTB) (fun _ => "Defense by AG or FTB counsel.")⟩
def timeBar : Article "CA:19390" :=
  ⟨direct (fun q : Date × Date => q.1.stamp>q.2.stamp)
    (fun (_began,_effectiveLastDate) => "Bar recovery of taxes.")⟩
def judgmentInterest : Article "CA:19391" :=
  ⟨onFacts (fun x : Date × Sum Date (Date × Date) =>
    let (payment,ending) := x
    let toDate := match ending with
       | .inl allowance => some allowance
       | .inr (selected,warrant) => if submitted selected 30 warrant then some selected else none
    (payment,toDate,"Rate under §19521"))⟩
def creditedJudgment : Article "CA:19392" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (againstFTB,taxesPlusInterest) := q
    (min againstFTB taxesPlusInterest,againstFTB-taxesPlusInterest))⟩
def favored : Article "CA:19393" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
    (fun (_coveredFinalInvalidity,_1705398_1705399_or23698Exception) =>
        "Recompute favored corporate tax disallowing offending deduction, exclusion or credit." )⟩
def disfavored : Article "CA:19394" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
    (fun (_adjudged17942DiscriminatoryOrUnfair,_timelyGroundedDisfavoredClaim) =>
       "Recompute disfavored fee to extent necessary to remedy only." )⟩
def cancel : Article "CA:19431" :=
  ⟨direct (fun illegallyLevied : Bool => illegallyLevied)
     (fun _ => "Record reasons, authorize cancellation.")⟩
end TaxLaw.ReleaseRefund
