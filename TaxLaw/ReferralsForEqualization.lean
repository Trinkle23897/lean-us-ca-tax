import TaxLaw.CountyDecisionDeadline
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive AppealedUse where
  | singleFamily | condo | cooperative | multi (units : Nat) | other
  deriving Repr, DecidableEq, ToJson, FromJson
def noHearingCeiling : AppealedUse → Bool
  | .multi n => n>0 && n≤4
  | .other => false
  | _ => true
structure OfficerDocket where
  application : LocalReview
  assessee : Bool
  requestedOfficer : Bool
  assessedDollars : Nat
  useOfProperty : AppealedUse
  ownerOccupiedResidence : Bool
  assentThreshold : Option Nat
  assessorAssented : Bool
  resolution1640_1 : Bool
  resolution1641_1 : Bool
  resolution1641_5Votes : Nat
  allSupervisors : Nat
  recommendedCents : Nat
  mailed : Date
  acceptRejectRequestAfterNotice : Bool
  boardAccepts : Option Bool
  directHearingApplication : Option Date
  deriving Repr, ToJson, FromJson
def officerRequest (x : OfficerDocket) : CountyEqualization.Referral :=
  ⟨x.assessee && timelyDocket x.application && x.requestedOfficer, true,
   if x.resolution1641_1 then .optional else .binding,x.assessedDollars,noHearingCeiling x.useOfProperty,
   x.ownerOccupiedResidence,x.assentThreshold,x.assessorAssented,x.recommendedCents,x.boardAccepts,none,none⟩
def appealedOfficerRows (src : String) (x : OfficerDocket) : Plan RegionalEffect :=
  let q := officerRequest x
  let ok := CountyEqualization.accepts q
  let finalOnly := ok && CountyEqualization.majority x.resolution1641_5Votes x.allSupervisors
  let optional := ok && !finalOnly && x.resolution1641_1
  let request := optional && x.acceptRejectRequestAfterNotice
  let direct := optional && !request
  match src with
  | "1637" => ⟨src,[regionalRow ok "Officer may hear under Article 1.",
      parcelTest (x.assessee && timelyDocket x.application),
      parcelTest (x.resolution1641_1 || q.assessed ≤ 500000 || q.privilegedHousingType),parcelTest x.requestedOfficer,
      regionalRow (CountyEqualization.assentRequired q) "Assessor assent required." ++
        parcelTest (!CountyEqualization.assentRequired q || q.assessorAssents)]⟩
  | "1640.1" => ⟨src,[
      regionalRow (ok && x.resolution1640_1 && !finalOnly)
        "Transmit written recommendation to party or agent at close or by mail, and to board. Explain nonbinding effect and parties' full hearing rights.",
      regionalRow x.resolution1640_1 "County resolution supersedes 1640."]⟩
  | "1641.1" => ⟨src,[regionalRow optional "Party or assessor may request board action. Decide such request without further testimony.",
      regionalAmount (request && x.boardAccepts == some true) x.recommendedCents,
      regionalRow (request && x.boardAccepts == some false) "Set local board hearing.",
      dueOn direct (California.Statute.plusDays 14 x.mailed) ++
      regionalRow (direct && x.directHearingApplication.any (DefaultSale.noticeWindow 0 14 x.mailed))
        "Set board hearing. Recommendation may be considered without binding board.",
      regionalRow x.resolution1641_1 "County resolution supersedes 1641."]⟩
  | _ => ⟨src,[regionalRow finalOnly "Final administrative decision without further board action." ++
      regionalAmount finalOnly x.recommendedCents,regionalRow finalOnly "Resolution supersedes 1640 and 1641."]⟩
def officerIllustration : OfficerDocket :=
  ⟨.annual regularExample,true,true,690000,.multi 4,false,some 650000,true,true,true,0,5,59000000,
   ⟨2025,12,3⟩,false,none,some ⟨2025,12,17⟩⟩
theorem four_units_escape_ceiling :
    CountyEqualization.accepts (officerRequest {officerIllustration with resolution1641_1 := false}) = true ∧
    CountyEqualization.accepts (officerRequest {officerIllustration with resolution1641_1 := false, useOfProperty := .multi 5}) = false :=
  by decide +kernel

structure UnitMiningAppeal where
  assesseeAllegesUnitaryMinerals : Bool
  countyApplications : List LocalReview
  filed : Date
  additionalOfficerChosen : Option Date
  asOf : Date
  allOfficersPresent : Bool
  votesUnitary : Nat
  votesNonunitary : Nat
  votesForValuation : Nat
  allocationsCents : List Nat
  wholeCents : Nat
  reportingCountyIndex : Nat
  reportReceived : Date
  writtenRejectionRequest : Option Date
  acceptsRecommendation : Option Bool
  deriving Repr, ToJson, FromJson
def miningPanelSize (count : Nat) := count + (if count%2 = 0 then 1 else 0)
theorem odd_mining_panel (n : Nat) : miningPanelSize n % 2 = 1 := by
  unfold miningPanelSize
  split <;> omega
def miningAppealRows (src : String) (x : UnitMiningAppeal) : Plan RegionalEffect :=
  let n := x.countyApplications.length
  let size := miningPanelSize n
  let eligible := n≥2 && x.assesseeAllegesUnitaryMinerals && x.countyApplications.all timelyDocket
  let extra := eligible && n<size
  let due := California.Statute.plusDays 60 x.filed
  let hears := eligible && x.allOfficersPresent
  let decision := hears && x.votesUnitary+x.votesNonunitary≤size
  let majority := fun votes => CountyEqualization.majority votes size
  let unitary := decision && majority x.votesUnitary
  let agrees := unitary && majority x.votesForValuation
  let balanced := x.allocationsCents.sum == x.wholeCents && x.allocationsCents.length == n
  let report := agrees && balanced && x.reportingCountyIndex<n
  let requested := x.writtenRejectionRequest.any (DefaultSale.noticeWindow 0 30 x.reportReceived)
  match src with
  | "1642" => ⟨src,[regionalRow eligible "Each county appoints one 1636 officer." ++
      regionalRow extra "Officers designate an additional member." ++ dueOn extra due ++
      regionalRow (extra && x.asOf.stamp>due.stamp && !x.additionalOfficerChosen.any (DefaultSale.noticeWindow 0 60 x.filed))
        "Office of Administrative Hearings designates extra officer.",
      regionalRow eligible "Article 1 hearing with all counties as parties. Panel majority selects sites.",
      regionalRow eligible "Apply 1638 representation, evidence and informal hearing rules.",regionalRow hears "Panel has quorum."]⟩
  | "1643" => ⟨src,[regionalRow hears "Hear evidence, determine unity and summarize proceedings." ++
      regionalRow unitary "Determine unit value and allocation by majority." ++
      seek (agrees && !balanced) "Reconcile county allocations to the whole." ++
      regionalAmount (agrees && balanced) x.wholeCents ++ x.allocationsCents.flatMap (regionalAmount (agrees && balanced)),
      regionalRow (decision && majority x.votesNonunitary) "Refer application to each county as locally filed."]⟩
  | _ =>
    let rejects := report && x.acceptsRecommendation == some false
    ⟨src,[dueOn report (California.Statute.plusDays 30 x.reportReceived) ++
        regionalRow (report && requested) "On written assessor or assessee request decide without further testimony.",
      regionalAmount (report && x.acceptsRecommendation == some true) (x.allocationsCents[x.reportingCountyIndex]?.getD 0),
      regionalRow rejects "Set rejection request as reduction application for hearing.",
      dueOn (report && !requested) (California.Statute.plusDays 60 x.reportReceived) ++
        regionalRow (report && !requested) "Decide without further testimony.",
      regionalRow rejects "Panel recommendation has rebuttable presumption of correctness."]⟩
def miningIllustration : UnitMiningAppeal :=
  ⟨true,[.annual regularExample,.irregular irregularExample],⟨2025,10,15⟩,some ⟨2025,12,12⟩,⟨2026,3,1⟩,
    true,2,1,2,[62000000,52000000],114000000,0,⟨2026,1,5⟩,some ⟨2026,2,4⟩,some false⟩
end TaxLaw.StateProcedureLaw
