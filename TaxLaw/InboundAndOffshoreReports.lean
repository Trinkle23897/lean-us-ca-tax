import TaxLaw.StateForeignEntityCopies
import TaxLaw.AttachedAssets
import TaxLaw.OutboundExchange
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive InternationalReport where
  | foreignOwnedDomestic (singleForeignPersonPeaksAfterAttributionBP : List (Nat × Nat))
  | outbound (transfer : Reorg.Reporting) (marketValueDollars : Nat) (intentional : Bool)
  | businessOfForeignCompany (usTradeAtAnyTime : Bool)
  | specifiedAssets (holder : Preparers.Holder) (specifiedDomesticEntity : Bool)
       (assetFoundAndInsufficientValuation : Bool)
  deriving Repr, ToJson, FromJson
inductive OverseasArticle where
  | owned | transfer | foreign | assets
  deriving Repr, DecidableEq
def overseasArticle : InternationalReport → OverseasArticle
  | .foreignOwnedDomestic .. => .owned
  | .outbound .. => .transfer
  | .businessOfForeignCompany .. => .foreign
  | .specifiedAssets .. => .assets
structure InternationalCase where
  yearBegan : Nat
  person : ForeignReportingPerson
  subjectToStateFiling : Bool
  regulatoryReportingExclusion : Bool
  facts : InternationalReport
  omittedCopy : Bool
  recordsNotMaintained : Bool
  default : ContinuingDefault
  reasonableCauseNotWillful : Bool
  causeSolelyForeignDisclosureSanction : Bool
  relatedForeignParty6038A : Bool
  process : RecordsDemand
  agreement : Option DisclosureAccount
  waivedForItemCents : Nat
  deriving Repr, ToJson, FromJson
def partnershipTransfer (p : InternationalReport) :=
  match p with | .outbound (.foreignPartnership ..) _ _ => true | _ => false
def internationalCoverage (p : InternationalCase) : Bool :=
  let x := p.person
  p.subjectToStateFiling && !p.regulatoryReportingExclusion && p.yearBegan ≥ 2016 &&
    match p.facts with
    | .foreignOwnedDomestic stakes =>
      x.corporation && x.domestic7701a4 && stakes.any (fun (v,n) => Preparers.domesticBps v n)
    | .outbound transfer _ _ => x.corporation && stateUSPerson x && Reorg.covered transfer
    | .businessOfForeignCompany activity => x.corporation && !x.domestic7701a4 && activity
    | .specifiedAssets h entity presumed =>
      if entity then stateUSPerson x && (h.aggregateEnd > 50000 || h.aggregatePeakUnderReportingRules > 75000)
      else h.specifiedIndividualRequiredToFileIncomeTaxReturn && (presumed || Preparers.hasAssets h)
def internationalClock (p : InternationalCase) :=
  let k := overseasArticle p.facts
  let records := k == .owned || k == .foreign
  let excused := p.reasonableCauseNotWillful && !(k == .assets && p.causeSolelyForeignDisclosureSanction)
  -- A and C shift both dates for the period of demonstrated cause.
  -- B and D use a cause exception to the penalty itself.
  defaultClock (internationalCoverage p) ((p.omittedCopy || (records && p.recordsNotMaintained)) &&
    (records || !excused)) (if records then p.default else {p.default with reasonableCauseThrough := none})
def grossInternationalPenalty (cUsesModifiedA : Bool) (p : InternationalCase) :=
  let d := internationalClock p
  match p.facts with
  | .foreignOwnedDomestic .. => 100*Preparers.computed 10000 none d
  | .outbound category dollars deliberate =>
    if partnershipTransfer p.facts || !Preparers.active d then 0 else
      (Reorg.enforcement ⟨dollars,0,category,false,false,deliberate⟩).1
  | .businessOfForeignCompany .. =>
    let rate := if p.yearBegan < 2025 || cUsesModifiedA then 10000 else 25000
    100*Preparers.computed rate none d
  | .specifiedAssets .. => 100*Preparers.ordinaryForeign d
def internationalPenalty (cUsesModifiedA : Bool) (p : InternationalCase) :=
  let a := p.agreement.filter (disclosureForTaxYear p.yearBegan)
  if a.any oldAssessmentWaived then 0
  else grossInternationalPenalty cUsesModifiedA p -
    (if a.any (fun x => discretionaryRelief x .foreign19141_5) then p.waivedForItemCents else 0)
def internationalProcedureRow (on a : Bool) (p : InternationalCase) :=
  let x := p.process
  directRow (on && recordsDiscretion p.recordsNotMaintained p.relatedForeignParty6038A x)
    (if a then "FTB discretion over deductions and property costs of the affected transaction."
      else "FTB discretion over treatment of the affected transaction or item.") ++
    directRow (on && x.dulyAuthorizedOrDeemedAgent) "Limited agency. Restrict legal process to the specified purpose." ++
    [clause (on && demandServed x) False (.deadline ((reviewRecordsBy true x).getD x.asOf)),
     clause (on && noncomplianceSent x) False (.deadline ((reviewRecordsBy false x).getD x.asOf))] ++
    directRow (on && demandServed x) "Ninety-day quash and noncompliance review. FTB may seek enforcement. Final orders appealable. Apply limitations suspension and 90-day minimum after final decision." ++
    directRow (on && a && reviewForeclosed x) "Determination binding for failure to bring timely review."
def internationalReportRows (src : String) (p : InternationalCase) : Plan Effect :=
  let scope := internationalCoverage p
  let k := overseasArticle p.facts
  let a := scope && k == .owned
  let b := scope && k == .transfer
  let c := scope && k == .foreign
  let d := scope && k == .assets
  let primary := internationalPenalty true p
  let other := internationalPenalty false p
  let raw := fun (on : Bool) => [clause (on && defaultDatesOK p.default) False (Effect.cents primary),
    clause (on && !defaultDatesOK p.default) False (.review "Check required filing, default, cure and notice dates.")]
  let row := directRow
  let summons := fun (on : Bool) => row on "Use a subpoena duces tecum in place of a summons."
  let authority := fun (on : Bool) => row on "Substitute section 19504 for IRC sections 7602, 7603 and 7604."
  ⟨src,[
    row a "Section 6038A foreign-owned domestic reporting corporation.",
    row a "Information and recordkeeping charge." ++ raw a,
    row a "Section 6038A(d) penalty amounts replaced with $10,000.",
    internationalProcedureRow a true p,authority a,summons a,
    row a "Superior courts in Los Angeles, Sacramento, San Diego or San Francisco." ++
      row (a && recordsCourt p.process) p.process.county,
    row (b && p.person.corporation) "Corporate outbound transfer rule.",
    row b "Section 6038B transfer reporting applies.",
    row b "Furnish a copy of the required IRS information.",
    raw (b && !partnershipTransfer p.facts),
    row (b && partnershipTransfer p.facts) "No paragraph (3)(A) information penalty for a section 6038B(a)(1)(B) transfer.",
    row c "Section 6038C foreign corporation in US business.",
    row c "Charge applying the $10,000 state modification through section 6038A(d)." ++ raw c ++
      [clause (c && primary != other) False (.review "Alternative under unmodified section 6038C incorporation. Verify the scope of the state substitution."),
       clause (c && primary != other) False (.cents other)],
    internationalProcedureRow c false p ++
      [clause (c && demandServed p.process) False (.review "Verify court and affected periods under the incorporated review provisions.")],
    authority c,summons c,
    row d "Section 6038D specified foreign financial assets.",
    row d "Section 6038D failure-to-furnish charge." ++ raw d,
    row scope "FTB submission is a copy of the information filed with the IRS.",
    row true "Apply modified federal definitions.",
    row p.person.domestic7701a4 "Domestic under section 7701(a)(4).",
    row (p.person.corporation && !p.person.domestic7701a4) "Foreign under section 7701(a)(5).",
    row (stateUSPerson p.person) "US person under the modified section 7701(a)(30).",
    row (p.yearBegan ≥ 2016) "Within the subdivision (g) transition period." ++
      [clause (p.yearBegan < 2016) False (.review "Use the earlier-year version.")]]⟩
def ownedDomesticReport : InternationalCase :=
  ⟨2024,stateDomesticFiler,true,false,.foreignOwnedDomestic [(2500,0)],true,true,controlChainCase.default,
    false,false,true,recordsSummonsExample,none,0⟩
theorem international_percentage_and_transfer_exception :
    let p := ownedDomesticReport
    internationalPenalty true p = 2000000 ∧
    !internationalCoverage {p with facts := .foreignOwnedDomestic [(2499,0),(2499,0)]} ∧
    internationalPenalty true {p with facts := .outbound .foreignCorporationNotExcluded 1500000 false} = 10000000 ∧
    internationalPenalty true {p with facts := .outbound (.foreignPartnership 1500000 1000) 1500000 true} = 0 :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
