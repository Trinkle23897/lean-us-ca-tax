import TaxLaw.CorporateSharePaths
import TaxLaw.AttributionInContext

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure OwnershipInquiry where
  use : BarrierLaw.Scope318
  register : ShareRegister
  waiverEstablished : Bool := false
  controlTest : Bool := false
  ordinaryRuleExpresslyApplies : Bool := false
  deriving Repr, FromJson, ToJson
def scopeMode (x : OwnershipInquiry) : Option ShareUse :=
  match x.use with
  | .redemption302 => some (if x.waiverEstablished then .termination302 else .ordinary)
  | .related304 =>
    if x.controlTest then some .control304
    else some (if x.waiverEstablished then .termination304 else .exchange304)
  | .purchase338h3 => some .purchase338
  | .disposition306b1A => some .ordinary
  | .otherExpress => if x.ordinaryRuleExpresslyApplies then some .ordinary else none
  | _ => none
def equityFinding (r : ShareRegister) (u : ShareUse) (basis : ShareWeight) : Finding :=
  let portion := equityRatio r u basis
  let label := match basis with
    | .vote => "voting power"
    | .allValue => "share value"
    | .common => "common stock"
    | .value301 => "§301(e) share value"
    | .value243 => "§243(c) share value"
  instructionIf (totalWeight r basis > 0)
    s!"Fraction of {label} = {portion.num}/{portion.den}."
def constructiveRows (x : OwnershipInquiry) : List Finding :=
  let r := x.register
  let mode := scopeMode x
  let u := mode.getD .direct
  let ok := mode.isSome && validShareRegister r
  let edges := (r.outstanding.flatMap (·.paths)).flatten
  let used := fun (p : Payout.Link → Bool) => ok && edges.any (fun e => p (shareLink e))
  let kin := used (fun k => Payout.direction k == .relative)
  let option := used (fun k => Payout.direction k == .option)
  let incoming := used (fun k => Payout.direction k == .toEntity)
  let outgoing := used (fun k => Payout.direction k == .fromEntity)
  let hasS := ok && edges.any fun e => match e with | .fromS .. | .toS .. => true | _ => false
  let ref := fun scope => instructionIf (x.use == scope)
  [reviewIf (!ok && x.use != .noApplication)
     "Confirm the applicable modifications, denominators, intermediate owners and disjoint blocks." ++
     instructionIf (x.use == .noApplication) "Apply only where expressly incorporated." ++
     (if ok then equityFinding r u .vote ++ equityFinding r u .allValue else []),
   instructionIf kin "Attribute direct and indirect family ownership, subject to any termination waiver.",
   instructionIf kin "Include the spouse unless legally separated by decree.",
   instructionIf kin "Include children, grandchildren and parents.",
   instructionIf kin "Count legal adoption as parentage.",
   instructionIf outgoing "From a partnership or estate use proportional ownership.",
   instructionIf outgoing "Use actuarial trust interests except for an exempt §401(a) employee trust.",
   instructionIf outgoing "Attribute the owned grantor portion to its owner.",
   instructionIf outgoing "From a corporation prorate by value at 50% or more, subject to §304.",
   instructionIf incoming "Attribute partner or estate-beneficiary holdings to the entity.",
   instructionIf incoming "Omit exempt employee trusts and contingent interests worth at most 5% at maximum trustee discretion.",
   instructionIf incoming "Attribute a grantor owner's stock to the trust.",
   instructionIf incoming "Attribute owner stock to a corporation at 50% or more in value, subject to §304.",
   instructionIf option "Include chains of options subject to the statutory use.",
   instructionIf ok "Treat deemed holdings as actual at the next step, subject to the two prohibitions.",
   instructionIf kin "Stop successive family attribution.",
   instructionIf incoming "Stop attribution into an entity and back out to another owner.",
   instructionIf (kin && option) "An independent option claim takes priority over family attribution of the same stock.",
   instructionIf hasS "Apply the S corporation substitution.",
   instructionIf hasS "Treat the S corporation as a partnership.",
   instructionIf hasS "Treat its shareholder as a partner.",
   instructionIf hasS "Restore corporation rules for ownership of that S corporation itself.",
   instructionIf (x.use != .noApplication) "Each borrowing section supplies its own modifications.",
   ref .redemption302 "§302 tests control and complete termination.",
   ref .related304 "§304 separates a 5% control threshold from the §302 exchange test.",
   ref .disposition306b1A "§306(b)(1)(A) tests termination.",
   ref .purchase338h3 "§338(h)(3) excludes option attribution.",
   ref .limits382l3 "Use §382(l)(3) for the specialized loss-owner computation.",
   ref .realty856d "Apply §856(d) modifications for rents.",
   ref .controlled958b "Apply §958(b) modifications at the relevant date.",
   ref .information6038e2 "Apply §6038(e)(2) for foreign reporting."]
def optionPaths : OwnershipInquiry := {use := .redemption302,register := throughOption}
inductive AttributionTopic where
  | constructive (x : OwnershipInquiry)
  deriving Repr, FromJson, ToJson
def attributionPlan : AttributionTopic → Plan Effect
  | .constructive x => ⟨"US:318",constructiveRows x⟩
abbrev shareholderAttributionRule := readPlan attributionPlan
theorem shareholderAttribution_cases (k : String) (x : AttributionTopic) (r : Judgments Effect) :
    resolve (shareholderAttributionRule k) x = some r ↔ permits (shareholderAttributionRule k) x r :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
