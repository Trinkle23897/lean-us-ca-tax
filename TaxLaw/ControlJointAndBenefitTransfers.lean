import TaxLaw.FamilyFormsOfTitle
import TaxLaw.PortionReassessed
import TaxLaw.EntityHeldRealty

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Title RealEstateLaw
open ReturnsAndCollectionLaw (resolve)

def changedEntityAssets (event : Holdings) : List Finding :=
  let answer := resolve (takeovers "64") event
  let portfolio := answer.bind fun r => match r with | .portfolio x => some x | _ => none
  let selected := match event with | .acquisition b => some b.transfer | _ => none
  let group := match event with | .related a => some a | _ => none
  let first := portfolio.any (·.changeInControl)
  let second := portfolio.any (·.crossedOriginalThreshold)
  let governed := portfolio.any (fun r => r.parcels.any (·.reset))
  let ask := answer.any (fun v => v == .ftbMustAsk true true || v == .ftbMustAsk true false)
  [instructionIf (portfolio.isSome && !governed) "No parcel reset on this entity transfer." ++ instructionIf (answer == some (.cooperativeException true)) "Apply §61(i)." ++ reviewIf answer.isNone "Verify portfolio, attribution, original cohort, exclusions and step transactions.",
   instructionIf (group.any sanctioned) "Farm Credit Act transaction or qualifying affiliate property transfer or tax-free §368 group reorganization." ++ reviewIf (group.any fun z => sanctioned z && !z.proofUnderPerjuryToAssessor) "Furnish proof under penalty of perjury.",
   instructionIf (group.any (·.chainOfCorporationsOneParent)) "Corporation chains with one common parent.",
   instructionIf (group.any (·.allNonparents100PctVotingOwnedByGroupExceptDirectors)) "All nonparent votes group held except directors’ qualifying shares.",
   instructionIf (group.any (·.parentDirect100PctInAtLeastOneExceptDirectors)) "Parent directly holds all such votes in at least one.",
   instructionIf first "Majority voting control or ownership acquired directly or indirectly. Apply exclusions asset by asset." ++ centsIf portfolio.isSome ((portfolio.map (·.annualBasicCents)).getD 0),
   instructionIf (portfolio.isSome && selected.any majorityToSole) "Since 1996 existing majority partner may become sole owner without new control. Apply step doctrine irrespective of continuity or dissolution.",
   instructionIf (second && !first) "Original holders immediately after §62(a)(2) transfer since March 1975 cumulatively pass half. Reappraise excluded cohort only." ++ countIf governed ((portfolio.map (fun r => (r.parcels.filter (·.reset)).length)).getD 0),
   optionalDate (if governed then selected.map (·.day) else none),
   instructionIf first "Subdivision (c) supersedes original-coowner rule.",
   instructionIf ask "Include FTB question on specified nonexempt entity returns.",
   instructionIf ask "Ask about California realty, cumulative majority transferred since 1975 or majority acquired during year.",
   instructionIf (answer == some (.ftbMustAsk true true)) "Send entity and transferee names and addresses to BOE."]

def solarTransferPortion (x : Solar) : List Finding :=
  let rule := instructionIf true
  [instructionIf (flipped x) "Disregard §64(c)(1) on qualifying active-system flip.",
   rule "Keep §64(c) for other real property.",
   instructionIf x.priorFlipOnThisPortion "Deny second exclusion on same system portion.",
   rule "Apply section definitions.",
   instructionIf x.active73 "System defined in §73.",
   instructionIf x.beforePlacedInService "Initial transfer before service.",
   instructionIf x.partnershipOrLLC "Require entire partnership flip arrangement.",
   instructionIf x.developerAndUnrelatedContributors "Developer and unrelated parties contribute.",
   instructionIf (x.majorityTaxAttributes && x.cumulativeCapitalOrProfitsMajority) "Investors initially receive tax attribute majority and capital or profits majority.",
   instructionIf (x.reductionAtAgreedYieldOrTerm && x.developerObtainsBothMajorities) "Yield or term flips ownership and profits to developer majority.",
   instructionIf (!x.initialInterestOrSubsequentAllocationNotSeparateSale) "Separate §64(c)(1) control transaction remains taxable.",
   instructionIf (!flipped x) "Other system reallocations receive no exclusion under this section."]

def distributionAmongJointTenants (p : Title.JointEvent × Bool) : List Finding :=
  let result := jointEffect p.1
  let operative := !p.2
  let transfer := match p.1 with | .createOrTransfer .. => true | _ => false
  let origin := match p.1 with | .terminateOriginalInB .. => true | _ => false
  let other := match p.1 with | .terminateOtherInB .. => true | _ => false
  [instructionIf p.2 "Apply §§62 or 63." ++ instructionIf (operative && result == .transferredOnly) "Reset only transferred joint interest.",
   instructionIf (operative && transfer && (result == .none || result == .originalsAndSpouses)) "Exclude surviving grantors’ conveyance. On creation mark original transferors and spouses.",
   instructionIf (operative && origin && result == .none) "No reappraisal when any vests in remaining original." ++ instructionIf (operative && result == .entireOriginalPortion) "Reappraise original portion." ++ instructionIf (operative && result == .allPreviouslyExcludedPlusTransfer) "Last original gone. Reappraise transferred and formerly excluded interests.",
   instructionIf (operative && other && result == .none) "Entire interest passes to original or all remaining including original. No reappraisal.",
   instructionIf (result == .rebuttable true true) "Presume original on March 1, 1975." ++ instructionIf (result == .rebuttable true false) "Presumption rebutted." ++ instructionIf (result == .rebuttable false false) "Historical presumption unavailable."]

def smallTransferredInterests (p : RealEstateLaw.Deeds) : List Finding :=
  let amount := (deedValues p).sum
  let result := resolve (yearOfDeeds "65.1") p
  let small := result == some (.negligible amount)
  let unit := result == some (.unitAndAttachedCommonShareChargeOnlyThatUnit amount)
  [centsIf (small || unit || result == some (.onlyTransferred amount)) amount ++
    instructionIf small "No reappraisal below both annual five percent and $10,000 thresholds." ++
    instructionIf (unit || result == some (.onlyTransferred amount)) "Reappraise transferred interests only." ++
    reviewIf result.isNone "Verify whole value, timing and complete assessment year.",
   instructionIf unit "Reappraise unit or lot and its appurtenant common interest.",
   instructionIf unit "Assign resulting taxes solely to that unit or lot."]

def erisaParcelChange (p : Title.PlanAction × Bool) : List Finding :=
  let result := resolve (transferAnalysis "66") (.benefits p.1 p.2)
  let qualified := result == some (.extent .excluded)
  let index : Nat := match p.1 with
    | .participantOrBeneficiaryInterest => 1
    | .contributedRealty => 2
    | .acquireEmployerControlVotingBps .. => 3
  [instructionIf qualified "No ownership change." ++ reviewIf result.isNone "Verify voting percentages.",
   instructionIf (qualified && index == 1) "Participant or beneficiary interest including vesting, distribution or termination.",
   instructionIf (qualified && index == 2) "Contribute realty to employee plan.",
   instructionIf (qualified && index == 3) "Plan acquires voting control of employer corporation.",
   instructionIf p.2 "Apply ERISA definitions."]

def solarFlipUsed (used : Bool) : Solar :=
  ⟨true,true,true,true,true,true,true,true,true,used⟩

theorem multiple_unit_sales_cross_small_portion_threshold :
    resolve (yearOfDeeds "65.1") (twoDeeds 499999 40000000) = some (.negligible 999999) ∧
    resolve (yearOfDeeds "65.1") (twoDeeds 500000 40000000) = some (.onlyTransferred 1000000) :=
  by decide +kernel

def localPartnerRelief (day : Nat) : Title.Partnership :=
  ⟨20150626,false,true,.spouseDeath,true,some day,true⟩

theorem reversal_window_ends_before_july_2022 :
    Title.reversal (localPartnerRelief 20220630) = true ∧
    Title.reversal (localPartnerRelief 20220701) = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
