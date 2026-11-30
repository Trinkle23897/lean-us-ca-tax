import TaxLaw.SettlementVoting
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

def settlementOfficial : SettlementOffice → String
  | .boardOfEqualization => "State Board of Equalization"
  | .franchise => "Franchise Tax Board"
  | .department => "director"
def delegatedOfficial : SettlementOffice → String
  | .boardOfEqualization => "executive director"
  | .franchise => "executive officer"
  | .department => "director"
def openingSettlementTerms (src : String) (q : DisputedSettlement) : List (List (Norm Effect)) :=
  let office := settlementAgency src
  let delegated := delegatedOfficial office
  let date := settlementDay office q
  let applies := disputeInScope src q && fitsVersion src date
  let r := q.recommendation
  let joint := office != .department
  let advice := applies && !q.smallSettlementRoute
  let deadline := advisoryDue r
  let late := deadline.any (fun d => (Procedure.earlier q.asOf r.attorneyGeneralWrittenConclusionSent).stamp > d.stamp)
  let eligible := belowSettlementThreshold office q
  let approved := TraderRights.granted (settlementVoteResult src q)
  let responsible := if joint then delegated ++ " or authorized chief counsel" else "chief counsel"
  [[clause applies False (.instruction
       "Agency, staff and Attorney General should pursue authorized resolutions of disputed protests, appeals and refund claims after reasonable evaluation of litigation cost and risk."),
    clause (q.civilDisputeUnderPart && q.stage == .other) False
       (.review "Identify an applicable protest, appeal or refund claim for this administrative settlement program.")]] ++
  (if joint then [directRow (advice && authorizedToRecommend office r)
     ("The " ++ responsible ++ " may recommend the settlement to the board itself after obtaining the required review.")] else []) ++
  [[clause advice False (Effect.instruction ("Before submission for approval, the " ++ responsible ++
       " must obtain and attach the Attorney General's written conclusions on overall reasonableness. Attorney General must review and advise within 30 days of receipt.")),
    clause (advice && deadline.isSome) False (.deadline (deadline.getD date)),
    clause (advice && late) False (.review "Check late or missing Attorney General conclusions.")],
   [clause (applies && eligible) False (.instruction (if joint then
       "The " ++ delegated ++ " and chief counsel jointly may approve the reduction." else
       "Director may approve a qualifying reduction without the Attorney General route.")),
    clause applies False (.cents (disputedReduction q)),
    clause (applies && joint && q.smallSettlementRoute && approved) False
       (.instruction ("The " ++ delegated ++ " must notify the board itself of the joint approval.")),
    clause (applies && q.smallSettlementRoute && !eligible) False (.review "Check the indexed limit and the separate principal and penalty reductions."),
    clause (office == .boardOfEqualization && applies) False (.cents 500000)]] ++
  settlementIndexRows office date q.indexes
def publicSettlementRecord (src : String) (q : DisputedSettlement) :=
  let office := settlementAgency src
  let showRecord := settlementPublication src q
  [[clause showRecord False (Effect.instruction ("File a public record of this reduction over $500 in the office of the " ++ delegatedOfficial office ++ ".")),
    clause (showRecord && office != .franchise) False (.instruction "Maintain the public record at least one year.")],
   directRow showRecord "List the names of the parties liable for the charge.",
   [clause showRecord False (.instruction "Include the total amount in dispute."),clause showRecord False (.cents q.disputed.sum)],
   [clause showRecord False (.instruction "Include the agreed amount."),clause showRecord False (.cents q.proposed.sum)],
   directRow showRecord "Summarize why settlement best serves California.",
   directRow (showRecord && !q.smallSettlementRoute) "Include the Attorney General's conclusion on overall reasonableness.",
   [clause showRecord False (.instruction "Exclude information on trade secrets, patents, processes, style of work, apparatus, business secrets and organization if disclosure would harm a party or national defense."),
    clause (showRecord && removeFromRecord q.disclosure) False (.instruction "Omit this sensitive item from the record.")]]
def settlementApprovalTerms (src : String) (q : DisputedSettlement) : List (List (Norm Effect)) :=
  let office := settlementAgency src
  let applies := disputeInScope src q && fitsVersion src (settlementDay office q)
  let submission := approvedSubmission office q
  let status := settlementVoteResult src q
  let board := office != .department
  let full := applies && submission.isSome && status != .ineligible
  let due := submission.map (California.Statute.plusDays 45)
  let remand := full && status == .rejected
  [directRow applies ("Participation by the " ++ settlementOfficial office ++ " is restricted to subdivision (e)."),
   [clause full False (.instruction "Approve or disapprove within 45 days of submission. Inaction deems the recommendation approved."),
    clause full False (.deadline (due.getD q.asOf)),
    clause (status == .approved) False (.instruction "Express approval."),
    clause (status == .deemed) False (.instruction "Approved by passage of the decision period."),
    clause (board && full && TraderRights.granted status) False
       (.instruction ("Refer back to the " ++ delegatedOfficial office ++ " or chief counsel according to the board decision.")),
    clause (applies && status == .ineligible) False (.review "Verify recommendation authority, Attorney General advice, submission and route.")],
   [clause (board && full) False (.instruction "Only a majority of the board may disapprove."),
    clause remand False (.instruction (if board then
        "Remand to staff for further negotiation. Executive or chief counsel may resubmit subject to the original requirements."
      else "Director and chief counsel may remand to staff for further negotiation. Resubmit subject to the original requirements."))]]
def closingSettlementTerms (src confidentiality : String) (q : DisputedSettlement) : List (List (Norm Effect)) :=
  let office := settlementAgency src
  let day := settlementDay office q
  let dispute := disputeInScope src q
  let current := dispute && fitsVersion src day
  let entered := settledAgreement src q
  let fraud := q.fraudShown || q.materialFactMisrepresented
  let binding := [clause entered fraud (Effect.instruction "Final and nonappealable."),
                  clause (entered && fraud) False (.instruction "Fraud or material misrepresentation exception applies.")]
  let privacy := directRow (if office == .franchise then entered else current)
     ("Except the prescribed public record, treat the settlement as confidential under " ++ confidentiality ++ ".")
  let closed := directRow current "Conduct the board's own settlement proceedings in closed session."
  let program := directRow true
     "To expedite implementation, Government Code Title 2, Division 3, Part 1, Chapter 3.5 (§11340 onward) is inapplicable to program determinations, rules, notices and guidelines."
  match office with
  | .department =>
    [binding] ++ (if confidentiality.isEmpty then [] else [privacy]) ++
    [program,[clause (dispute && day.stamp ≥ 20240101) False (.instruction "Amendments apply to approvals from January 1, 2024."),
              clause (dispute && !current) False (.review "Check the earlier version for approvals before 2024.")]]
  | .boardOfEqualization => [
      binding, closed ++ privacy,
      [clause (dispute && day.stamp ≥ 19960101) False (.instruction "Applies to disputes existing on or after January 1, 1996."),
       clause (dispute && !current) False (.review "Check the earlier text and the version of the small settlement rule.")], program]
  | .franchise =>
    let boardApproval := !q.smallSettlementRoute && TraderRights.granted (settlementVoteResult src q)
    [binding,
     directRow current "Settlement may include matters otherwise covered by a §19441 agreement.",
     directRow entered "Federal-adjustment assessments and refunds under §§19059, 19060 and 19311 remain available.",
     closed,privacy,
     [clause (current && excludedFromProof q) False
        (.instruction "Exclude the proffered negotiation evidence. Offers are barred for all purposes including impeachment and administrative appeals."),
      clause (current && q.withinEvidenceCode1152Exception) False
        (.review "Apply Evidence Code §1152 to the specified negotiation evidence.")],
     directRow boardApproval "Final and conclusive to the extent of a §19441 agreement approved by FTB itself.",
     directRow dispute "The civil tax dispute must exist on or after the effective date of the act adding subdivision (h).",
     program,
     [clause current False (.instruction "Apply the 2002 chapter 258 amendments for settlements approved from January 1, 2003."),
      clause (dispute && !current) False (.review "Check the earlier settlement rules and effective dates.")],
     directRow (dispute && q.negotiationBegan.stamp ≥ 20071005)
       "Apply 2007 chapter 309 to negotiations entered on or after enactment regardless of taxable year."]
def disputedSettlementRows (src confidentiality : String) (q : DisputedSettlement) : Plan Effect :=
  ⟨src,openingSettlementTerms src q ++ publicSettlementRecord src q ++
       settlementApprovalTerms src q ++ closingSettlementTerms src confidentiality q⟩
theorem publication_duration_differs :
    claimAt (decidePlan (disputedSettlementRows "19442" "§19542" disputeExample)) 10 1 = some .unmet ∧
    claimAt (decidePlan (disputedSettlementRows "32471" "§32455" disputeExample)) 4 1 =
       some (.enacted (.instruction "Maintain the public record at least one year.")) ∧
    !disputeInScope "43522" {disputeExample with healthSafetyFeeUnder := "25205.5"} := by decide +kernel
end TaxLaw.StateProcedureLaw
