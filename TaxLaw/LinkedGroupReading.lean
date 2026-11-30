import TaxLaw.CollectionFromStapledCompanies
import TaxLaw.CaliforniaGroupMembership

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def collectionRow (a : Option StapleAssessment) (active : Bool) : Finding :=
  let costs := a.bind (collectStaple active)
  let cap := costs.map (·.2)
  reviewIf (a.isSome && costs.isNone) "Check assessment, demands, unpaid amounts and direct ownership periods." ++
  optionalDate (if active && costs.isSome then a.map (·.assessed) else none) ++
  instructionIf (active && costs.isSome) "Same deemed assessment date. Dollar limits below are alternative sources of the same unpaid tax." ++
  optionalAmount (if active then costs.map (·.1) else none) ++
  shareIf (active && cap.isSome) (cap.getD 0).num.toNat (cap.getD 0).den

def foreignStapleRows (x : JoinedEntities) (a : Option StapleAssessment) : List Finding :=
  let out := linkedStatus x
  let ok := out.isSome
  let home := out.any (·.deemedDomestic)
  let stock := out.any (·.attributeStock1563)
  let direct := fun s => ratioIf stock (tied269B s).votes (total269B s).votes ++
                         ratioIf stock (tied269B s).value (total269B s).value
  let mixed := ok && mixedPair x
  [instructionIf ok "Apply the statutory rules subject to Treas. Reg. §1.269B-1." ++
     reviewIf (!ok) "Check required transfers, linked classes, ownership, history and the Commissioner's order.",
   instructionIf home "Tax worldwide income under §11. Check special branch and withholding rules." ++
     instructionIf (out.any (·.deemedReorganizationF)) "Status changes by a deemed §368(a)(1)(F) reorganization. Apply §367 and closing-year rules." ++
     instructionIf (out.any (·.foreignExclusion1504)) "Foreign under §1504(b). No §1501 consolidation or §243(b) treatment through this pair." ++
     instructionIf (out.any (·.domesticForCertainCreditAndInterestRules)) "Domestic for Regulations §§1.904(i)-1 and 1.861-11T(d)(6)." ++
     instructionIf (out.any (·.ownByHistoricalElection)) "Apply the binding 1984 subsidiary election." ++
     instructionIf (mixed && x.historical == .qualifiedPuertoRican1983) "Apply the historic qualified Puerto Rican exception.",
   instructionIf stock "For §1563, attribute linked stock to the other corporation. First issuer then second, vote and value." ++
     direct x.first ++ direct x.second,
   instructionIf (out.any (·.aggregateForRIC)) "One entity for RIC qualification." ++
     instructionIf (out.any (·.aggregateForREIT)) "One entity for REIT qualification." ++
     reviewIf (ok && x.grandfatheredREIT) "Apply Pub. L. 98-369 §136(c) and the subsequent 1998 REIT restrictions.",
   instructionIf (ok && mayDisregard269B x) "The Commissioner may disregard stapling for deemed domestic status." ++ collectionRow a home,
   instructionIf ok "Test aggregate beneficial interests across classes.",
   countIf ok (linkedGroup x).length,
   instructionIf (out.any (·.aggregateForRIC)) "Each entity exceeds half by beneficial value.",
   countIf ok x.terms.length ++ instructionIf (ok && !x.terms.isEmpty) "Linked by ownership form, transfer restriction or other terms.",
   instructionIf home "Treaty exemptions and reduced rates cannot displace deemed domestic taxation." ++
     instructionIf (mixed && x.historical == .continuing1983Treaty) "Continued June 30, 1983 treaty eligibility under Reg. §1.269B-1(g)(5).",
   instructionIf (mixed && bothForeignOwned x) "Established foreign ownership of both corporations defeats §269B(a)(1).",
   instructionIf mixed "Both U.S. ownership fractions in each corporation must be strictly below one half.",
   ratioIf mixed x.first.usVotes (total269B x.first).votes ++ ratioIf mixed x.second.usVotes (total269B x.second).votes,
   ratioIf mixed x.first.usValue (total269B x.first).value ++ ratioIf mixed x.second.usValue (total269B x.second).value,
   instructionIf mixed "Count §7701(a)(30) persons under direct ownership, §958(a)(2),(3) and §318(a)(4)."]

def stateAttributionRows (s : MembershipProof) (ok : Bool) : List Finding :=
  let boards := allGroupBoards s
  let titles := boards.flatMap voteLots
  let individual := (s.samePerson.filter (fun b => owner25105 b == .individual)).flatMap voteLots
  let paths := titles.flatMap (·.indirect)
  let use := fun (t : TitleVotes) =>
    (countedVotes false .individual t).any (fun n => n > 0)
  let spouse := individual.any fun t =>
    use t && t.relative.any (fun r => match r with | .spouse => true | _ => false)
  let child := individual.any fun t =>
    use t && t.relative.any (fun r => match r with | .ownChild _ | .spouseChild _ => true | _ => false)
  let controlled := paths.any fun r => match r with | .corporationOrItsGroup yes => yes | _ => false
  let partner := paths.any fun r => match r with | .partnership _ false _ => true | _ => false
  let limited := paths.any fun r => match r with | .partnership _ true true => true | _ => false
  let transfer := fun (short : Bool) =>
    titles.any (fun t => t.voteTransfer && (if short then t.noLongerThanYear else t.revocableDevice)) ||
      boards.any (fun b => match b with
        | .seats t => t.retainedOwnership && (if short then t.transferAtMostYear else t.revocableDevice)
        | _ => false)
  [instructionIf ok "Count title and constructive ownership. Deduplicate stock.",
   instructionIf (ok && !individual.isEmpty) "Check individual attribution separately from the family pool.",
   instructionIf (ok && spouse) "Attribute spouse's stock.",
   instructionIf (ok && child) "Attribute qualifying child or stepchild under 21, including adopted children.",
   instructionIf (ok && individual.any (fun t => use t && t.indirect.any viaFamilyTrust))
     "Count the relevant beneficial portion through executor, trustee or grantor.",
   instructionIf (ok && controlled) "Pass corporate or group stock to the majority-vote shareholder.",
   instructionIf (ok && partner) "Multiply nonlimited capital interests through eligible tiers.",
   instructionIf (ok && limited) "Pass the capital share to a limited partner where a connected general partner qualifies.",
   instructionIf ok "Apply state definitions of corporation, person and voting power.",
   instructionIf ok "Includes S corporations and corporations under §§23038 and 23038.5.",
   instructionIf ok "Individuals, trusts, estates, qualified employee plans, limited partnerships and corporations qualify as persons.",
   instructionIf ok "Count classes electing directors.",
   instructionIf ok "Use power to elect a majority of directors for a majority of voting power.",
   instructionIf (ok && (transfer true || transfer false)) "Include qualifying transfers with ownership retained.",
   instructionIf (ok && transfer true) "Transfer for one year or less.",
   instructionIf (ok && transfer false) "Revocable proxy, trust, shareholder agreement or similar device."]

def groupDecisionRows (x : JoinedEntities) (s : MembershipProof) : List Finding :=
  let y := corporateControl25105 x s
  let result := y.bind CompanyGroupLaw.stateGroup
  let ok := result.isSome
  let test := fun (f : Multistate.Common → Bool) => ok && y.any (fun t => f t.present)
  let changed := ok && s.gap.isSome
  let continued := result.any (·.commonControl)
  let chain := test (·.directMajorityAndConnectedChainMajorities)
  let bound := test (·.majorityStapledEach)
  let family := test (·.familyMajorityEachWithoutFamilyAttribution)
  [instructionIf (result.any (·.includedOnThisReport)) "Include this group's income and factors." ++
     instructionIf (ok && !result.any (·.includedOnThisReport)) "Exclude on this route. Test §25102 independently." ++
     reviewIf (!ok) "Resolve corporate status, ownership, ordered links, elections and chronology.",
   instructionIf continued "Commonly controlled group.",
   instructionIf chain "Connected parent and subsidiary chain.",
   instructionIf (ok && s.chain.head?.any (fun b => evidenceBoard false b == some true)) "First link has parent majority.",
   instructionIf chain "Every subsidiary has a majority link to qualifying members.",
   instructionIf (test (·.samePersonMajorityEach)) "Same person controls each corporation.",
   instructionIf bound "Stapled corporate group.",
   ratioIf ok (tied269B x.first).votingStock (total269B x.first).votingStock ++
     ratioIf ok (tied269B x.second).votingStock (total269B x.second).votingStock ++
     instructionIf bound "More than half of ownership of voting stock in each member is stapled.",
   instructionIf (ok && !x.terms.isEmpty) "Interests transferred together under the terms.",
   instructionIf family "Pool the named family and their spouses without §25105(e)(1) attribution.",
   instructionIf (result.any (·.electionNeeded)) "Select one group. Earlier choice binds until FTB approves revocation." ++
     instructionIf (result.any (·.electionNeeded) && y.any CompanyGroupLaw.choiceInForce) "Binding choice is this group.",
   instructionIf (changed && !continued) "Membership terminates for the affected year or part year.",
   instructionIf (changed && s.gap.any (·.immediatelyAfterDisposition)) "Immediate restoration preserves membership.",
   instructionIf (changed && s.gap.any (fun g => withinTwoYears25105 g && g.ftbContinuesGroup))
     "FTB continues membership after timely restoration.",
   instructionIf (family && s.requestedAndProvedIndependent482Control)
     "Exclude these members on the family route after showing different actual controlling interests."] ++
  stateAttributionRows s ok ++
  [instructionIf ok "FTB may issue necessary implementing regulations.",
   instructionIf ok "Apply regulations for making and revoking group elections.",
   instructionIf ok "Regulations may disregard other vote transfers.",
   instructionIf ok "Regulations may recognize additional persons.",
   instructionIf ok "Regulations may count options, warrants and convertible obligations as stock.",
   instructionIf ok "Regulations may attribute trust or estate shares for beneficial interests or fiduciary powers.",
   instructionIf ok "Regulations may recognize voting powers under a partnership agreement.",
   instructionIf ok "2025 satisfies the January 1, 1995 starting date."]

inductive LinkedGroupFacts where
  | stapled269B (x : JoinedEntities) (a : Option StapleAssessment)
  | california25105 (x : JoinedEntities) (evidence : MembershipProof)
  deriving Repr, FromJson, ToJson
def linkedGroupPlan : LinkedGroupFacts → Plan Effect
  | .stapled269B x a => ⟨"US:269B",foreignStapleRows x a⟩
  | .california25105 x s => ⟨"25105",groupDecisionRows x s⟩
abbrev linkedOwnershipRule := readPlan linkedGroupPlan
theorem linkedOwnership_cases (k : String) (q : LinkedGroupFacts) (v : Judgments Effect) :
    resolve (linkedOwnershipRule k) q = some v ↔ permits (linkedOwnershipRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
