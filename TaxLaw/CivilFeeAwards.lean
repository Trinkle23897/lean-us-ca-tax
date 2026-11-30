import TaxLaw.ReimbursementInCivilCourt
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw
def civilCostRows (src : String) (income : Bool) (x : CivilCostClaim) : Plan Effect :=
  let proceeding := costCaseCovered x
  let whenCase := directRow proceeding
  let ceiling := allowableCostAward income x
  let active := costsAvailable income x
  let grant := [
    clause active False (.instruction "The court may award the prevailing party reasonable litigation costs up to this limit."),
    clause (proceeding && ceiling.isSome) False (.cents (ceiling.getD 0)),
    clause ceiling.isNone False (.review "Reconcile findings on justification. Check service dates, index and eligible costs.")]
  let start := if income then [grant] else [
    directRow x.civil "A civil proceeding is required.",
    directRow (x.stateParty && x.determinationCollectionOrRefundUnderPart)
      "Proceeding by or against California concerning determination, collection or refund of tax, interest or penalty.",
    directRow x.californiaCourtOfRecord "A California court of record hears the proceeding.",grant]
  let remedies := [
    [clause (proceeding && !costCaseExhausted income x) False (.instruction "Withhold award until the court finds exhaustion of available administrative remedies."),
     clause (proceeding && income) False (.instruction "Account for an available section 19324 appeal. Ignore refusal to extend assessment time.")],
    whenCase "Limit the award to costs allocated to California."]
  let declaratory := if income then [] else [
    directRow (proceeding && x.declaratory) "Declaratory judgment proceedings are excluded."]
  let invoices := [
    whenCase "Exclude the portions the prevailing party unreasonably prolonged.",
    whenCase "Apply the litigation-cost and prevailing-party definitions.",
    whenCase "Allow qualifying litigation expenses.",
    whenCase "Include reasonable court costs.",
    whenCase "Use prevailing market rates for the kind or quality of services.",
    whenCase "Limit reasonable expert witness expenses to the highest rate paid by the state.",
    whenCase "Include preparation studies, reports, tests and projects found necessary by the court.",
    whenCase (if income then "Apply the indexed $125 rate, rounded to nearest $10 from 2001, unless a special factor justifies a higher court rate."
      else "Apply the $75 hourly ceiling unless the court allows an increase for cost of living or special factors.")]
  let party := directRow (prevailedForCosts income x) "A party other than the state or the taxpayer's creditor meets the prevailing-party test."
  let amount := directRow (proceeding && x.substantialAmountSuccess) "Substantial success on the amount in controversy."
  let issue := directRow (proceeding && x.substantialIssueSuccess) "Substantial success on the most significant issue or set of issues."
  let who := if income then [
    whenCase "Free or nominal fees may support a larger award payable to the attorney or employer.",
    party,amount,issue,
    directRow (proceeding && !inconsistentCostFindings x && x.positionProvedJustifiedByState)
      "The state established substantial justification. Deny prevailing-party status.",
    directRow (proceeding && ignoredCostGuidance x) "Ignoring applicable published guidance raises a rebuttable presumption of inadequate justification.",
    directRow (proceeding && (publicGuidanceForCosts x || personalGuidanceForCosts x)) "This is a qualifying kind of guidance.",
    directRow (proceeding && publicGuidanceForCosts x) "Published regulation, ruling, notice, release or announcement.",
    directRow (proceeding && personalGuidanceForCosts x) "Chief Counsel ruling or determination letter issued to this taxpayer.",
    directRow (proceeding && x.adverseSimilarPublishedAppealOtherDistrict)
       "Consider the FTB's loss on substantially similar issues in a published California appellate decision from another district."]
    else [party,directRow (proceeding && !inconsistentCostFindings x && x.positionProvedUnjustifiedByParty)
       "The party established that California's position lacked substantial justification.",amount,issue]
  let decision := [
    whenCase "Determine prevailing status by court or agreement.",
    directRow (proceeding && x.selectedBy == .court) "The court determined status.",
    directRow (proceeding && x.selectedBy == .byAgreement) "The parties determined status by agreement.",
    directRow x.civil "Civil actions are included."]
  let combine := directRow (proceeding && costProceedingsJoined x)
    "Treat joinable actions or returns, including any joint return, as one proceeding even if not actually joined."
  let related := if income then [combine] else [
    whenCase "Examine possible joinder or consolidation, subject to the court's discretion.",
    directRow (proceeding && x.actionsJoinable) "Multiple actions could be joined or consolidated.",
    directRow (proceeding && x.sameTaxpayerReturnsJoinableInCourt) "Cases involve the same taxpayer's returns and could be joined in the same court.",combine]
  let order := [
    whenCase "Include the award or denial in the decision or judgment. The same appeal procedure governs.",
    whenCase "Consider both judicial and underlying administrative positions.",
    whenCase "Include California's civil litigation position.",
    whenCase "Include relevant administrative action or inaction and all subsequent action or inaction."]
  let old := if income then [[clause (x.invoices.any (fun f => !invoiceApplicable true f)) False
     (.review "The changes cover costs and services more than 180 days after October 10, 1999.")]] else []
  ⟨src,start ++ remedies ++ declaratory ++ invoices ++ who ++ decision ++ related ++ order ++ old⟩
end TaxLaw.StateProcedureLaw
