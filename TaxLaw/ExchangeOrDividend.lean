import TaxLaw.ShareReductionTests
import TaxLaw.ConstructiveShareholder

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def exchangeRows302 (x : ShareExit) : List Finding :=
  let result := classifyExit false false x
  let ok := result.isSome
  let a := result.getD ⟨0,0,false,0,0,[]⟩
  let r := redemptiveStatus false false true x
  let c := r.control
  let contracted := ok && r.withinYearOfPlanOrNext &&
    (r.corporateContractionProved || r.terminatesQualifiedBusinessAndMaintainsAnother)
  let h := noncompanyShare x.holder
  let endInterest := ok && r.allStockTerminatedIgnoringFamily &&
    (!r.familyRequired || (Payout.canWaive r.waiver && !Payout.reopened r))
  [instructionIf ok s!"Treat {a.exchanged}/{a.total} as an exchange under §302(a)." ++
     reviewIf (!ok) "Resolve stock and waiver history, an independent meaningful reduction, and any overriding provisions.",
   instructionIf (ok && r.notEssentiallyEquivalent) "Not essentially equivalent to a dividend at shareholder level.",
   instructionIf (ok && a.substantiallyDisproportionate) "Substantially disproportionate.",
   instructionIf (ok && 2*c.voteAfter.owned < c.voteAfter.outstanding) "Post-redemption vote below half.",
   instructionIf ok "Compare exact post-redemption and pre-redemption fractions.",
   instructionIf ok s!"Post-redemption voting fraction {c.voteAfter.owned}/{c.voteAfter.outstanding}.",
   instructionIf (ok && Payout.falls c.voteBefore c.voteAfter) "Vote falls strictly below four fifths.",
   instructionIf ok s!"Pre-redemption voting fraction {c.voteBefore.owned}/{c.voteBefore.outstanding}.",
   instructionIf (ok && Payout.falls c.commonBefore c.commonAfter)
      "Common stock passes the separate strict decline test. Weight multiple classes by fair market value.",
   instructionIf (ok && x.coordinatedPlanFailsOverall) "Series defeats the disproportionate ground.",
   instructionIf endInterest "Complete redemption of the owner's interest.",
   instructionIf (contracted && h.1 > 0) "Partial liquidation qualifies for exchange to the extent held by noncorporate owners.",
   instructionIf (ok && h.1 > 0) s!"Noncorporate portion {h.1}/{h.2}.",
   instructionIf contracted "Issuer-level partial liquidation.",
   instructionIf (ok && r.demandRedemptionOpenPublicRIC) "Qualifying public RIC redemption.",
   instructionIf (ok && x.onDemand) "Holder demanded the redemption.",
   instructionIf (ok && x.onlyDemandShares) "Only demand-redeemable shares outstanding.",
   instructionIf ok "Test (b)(1) independently. If termination also qualifies under (1), (2) or (4), disregard the later-interest condition."]

def reacquisitionFinding (state : Bool) (x : ShareExit) : Finding :=
  let result := classifyExit false state x
  let events := (x.waiver.map (regainedInterests x.on)).getD []
  let active := result.any (fun r => r.reopened > 0)
  instructionIf active "The required limitations periods include a full year following each prescribed notice." ++
    (if active then events.flatMap fun e =>
      let last := oneYearFromNotice state e
      optionalDate last ++ reviewIf last.isNone "Establish a valid notice and the one-year endpoint." ++
      instructionIf (!state) "Reg. §1.302-4 requires notice within 30 days of acquisition." ++
      reviewIf (!state && e.properNoticeUS.any (fun n => civilDay n > civilDay e.on+30))
        "Check whether the notice and any deadline adjustment meet the regulation."
    else [])
def waiverRows302 (x : ShareExit) : List Finding :=
  let result := classifyExit false false x
  let ok := result.isSome
  let a := result.getD ⟨0,0,false,0,0,[]⟩
  let applied := ok && a.waiverReliedUpon > 0
  let w := statement302 false x
  let people := ok && x.holder != .individual && x.waiver.isSome
  let old := (x.waiver.map (restrictedTransfers x.on)).getD []
  let received := fun (t : PriorTransfer302) =>
    match t.kind with | .receivedRedeemedShares _ => true | _ => false
  [instructionIf ok "Apply §318. Separate the family waiver for complete termination.",
   instructionIf applied "Complete termination relies on the family attribution waiver.",
   instructionIf (ok && w.noInterestExceptCreditor) "No managerial, employee or other immediate interest beyond a creditor claim.",
   instructionIf (applied && a.reopened > 0) "Acquisition in ten years terminates the waiver." ++
     instructionIf (applied && a.reopened == 0 &&
       x.waiver.any (fun h => h.asOf.stamp < (ISO.afterMonths x.on 120).stamp))
       "Continue to monitor disqualifying acquisitions through the ten-year period.",
   instructionIf (ok && w.agreementNoticeAndRecords) "First-return agreement and records covering later acquisitions.",
   reacquisitionFinding false x ++ instructionIf (a.reopened > 0)
     "§§6501 and 6502 reach the resulting deficiency, interest and additions.",
   instructionIf (ok && w.disallowedTransferInPriorTenYears && !w.notPrincipalTaxAvoidancePurpose)
     "A related transfer within the ten-year lookback bars the waiver.",
   instructionIf (ok && old.any received) "Redeemed shares came from a holder whose stock is attributed.",
   instructionIf (ok && old.any (fun t => !received t))
     "Current attributed owner received shares from the distributee or related person outside this simultaneous redemption.",
   instructionIf (ok && !old.isEmpty && w.notPrincipalTaxAvoidancePurpose) "No relevant transfer had a principal avoidance purpose.",
   instructionIf people "For an entity, test related persons as well.",
   instructionIf (people && w.noInterestExceptCreditor && w.agreementNoticeAndRecords &&
      !w.subsequentAcquisitionWithinTenYearsNotInherited) "All participants satisfy the interest and agreement conditions to date.",
   instructionIf (people && w.entityConditionsIfAny) "Each related person accepted joint and several liability.",
   instructionIf people "Include related persons for subsequent acquisition and prior dispositions under (B)(ii).",
   instructionIf people "Use the entity-specific definitions.",
   instructionIf people "A partnership, estate, trust or corporation is an entity.",
   instructionIf people "Family-to-person then person-to-entity attribution identifies related persons.",
   instructionIf (ok && a.exchanged < a.total)
     s!"Absent a superseding rule, apply §301 to {a.total-a.exchanged}/{a.total}."]
def partialRows302 (x : ShareExit) : List Finding :=
  let ok := testableExit x
  let plan := ok && x.contraction.isSome
  let r := redemptiveStatus false false true x
  let safe := plan && r.terminatesQualifiedBusinessAndMaintainsAnother
  let established := plan && (safe || r.corporateContractionProved)
  let h := noncompanyShare x.holder
  [instructionIf (established && r.withinYearOfPlanOrNext) "Corporate partial liquidation.",
   instructionIf established "Distribution is independently dissimilar to a dividend at issuer level.",
   instructionIf (plan && r.withinYearOfPlanOrNext) "Pursuant to plan in the adoption or succeeding taxable year.",
   instructionIf safe "Both qualified activities establish contraction.",
   instructionIf (plan && x.contraction.any (fun t => t.businessCeasedOrDistributed.any (qualifiedActivity302 x.on)))
     "Qualified business terminated or its assets distributed.",
   instructionIf (plan && x.contraction.any (fun t => t.activeImmediatelyAfter.any (qualifiedActivity302 x.on)))
     "Qualified business active immediately afterwards.",
   instructionIf plan "Apply the activity tests to each business.",
   dateIf plan (firstOfEndingYears x.on 5),
   instructionIf safe "Neither business acquired in a taxable transaction in the testing period.",
   instructionIf plan "Pro rata status is immaterial to the two-business test.",
   instructionIf (plan && h.2 > 0) s!"Look through partnership, estate or trust proportionately. Noncorporate share {h.1}/{h.2}.",
   instructionIf ok "Check special redemption provisions.",
   instructionIf ok "Apply §303 for death taxes.",
   instructionIf ok "Apply §306 for specified stock.",
   instructionIf ok "Apply §331 for complete liquidation."]

def limitationRows302 (firm : Bool) (x : ShareExit) : List Finding :=
  let applies := (x.holder == .corporation) == firm
  let r := classifyExit false true x
  [instructionIf (applies && firm)
     "Substitute Chapters 4 and 5 of Part 10.2 and the California personal and corporate taxes." ++
   instructionIf (applies && !firm) "Extend periods under R&TC §§19057 and 19371." ++
   reviewIf (applies && r.isNone) "Establish the redemption, related-party waiver and notices." ++
   (if applies then reacquisitionFinding true x else [])]

def entityReentry (liable : Bool) : ShareExit :=
  let outside := commonBlock 2 70 70 [[.via (.byRelative .parent),.via (.toCorporation 60 100)]]
  let x := familyExit true true
  let w := x.waiver.map (fun h =>
    {h with distributee := {statementWithFirstReturnAndRecords := true},
            relatedUnder318a1Then3 := [{h.distributee with jointAndSeveral := liable}]})
  {x with holder := .corporation,waiver := w,
          before := ⟨[commonBlock 1 30 30 [[]],outside],true,true⟩,after := ⟨[outside],true,true⟩}
theorem entity_and_related_person_both_bound :
    classifyExit false true (entityReentry true) = some ⟨0,1,false,1,1,[some ⟨2027,3,16⟩]⟩ ∧
    classifyExit false true (entityReentry false) = some ⟨0,1,false,0,0,[]⟩ := by decide +kernel

inductive RedemptionExchange where
  | exchange302 (facts : ShareExit)
  | notice17322 (facts : ShareExit)
  | notice24453 (facts : ShareExit)
  deriving Repr, ToJson, FromJson
def exchangePlan302 : RedemptionExchange → Plan Effect
  | .exchange302 x => ⟨"US:302",exchangeRows302 x ++ waiverRows302 x ++ partialRows302 x⟩
  | .notice17322 x => ⟨"17322",limitationRows302 false x⟩
  | .notice24453 x => ⟨"24453",limitationRows302 true x⟩
abbrev redemptionExchangeRule := readPlan exchangePlan302
theorem redemptionExchange_cases (k : String) (x : RedemptionExchange) (r : Judgments Effect) :
    resolve (redemptionExchangeRule k) x = some r ↔ permits (redemptionExchangeRule k) x r :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
