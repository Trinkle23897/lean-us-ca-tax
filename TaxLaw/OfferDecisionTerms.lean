import TaxLaw.CompromiseEnforcement
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw
open California (Date)

def alcoholOffer := CompromiseProgram.excise (.program .alcohol)
def tobaccoOffer := CompromiseProgram.excise (.program .tobacco)
def offerExecutive (k : CompromiseProgram) :=
  if k == .income then "executive officer" else "executive director"
def offerOpening (k : CompromiseProgram) (v : OfferText) (q : OfferApplication) : List (List (Norm Effect)) :=
  let active := offerVersionApplies k v q
  let eligible := eligibleCompromise k v q
  let actor := offerApprover k q
  let reduction := principalReduction q.debt
  let approved := TraderRights.granted (decideOffer k v q)
  let joint := offerExecutive k ++ " and chief counsel"
  let earlier := k == .sales || k == .excise (.program .tank) || k == .excise (.program .useFuel)
  let dated := v != .from2028 && k != .income && k != alcoholOffer
  let combined := [clause active False (Effect.cents reduction),
                   clause approved False (.instruction "Offer in compromise approved."),
                   clause (active && dated) False (.instruction (if earlier then
                      "Statutory authority begins January 1, 2003." else "Statutory authority begins January 1, 2007.")),
                   clause (active && q.decision.isSome && (effectiveOfferVote k q).isNone) False
                     (.review "Check the decision date, officer, delegation and joint recommendation.")]
  let finalDebt := active && finalDebtBy k q.debt (compromiseDate k q)
  let definition := [clause finalDebt False (Effect.instruction "Covered final liability includes related interest, additions, penalties and other assessed amounts."),
                     clause finalDebt False (.cents q.debt.unpaid.sum)]
  if v == .standing then
    let cutoff := (toCompromiseBoard k q).map (California.Statute.plusDays 45)
    [directRow (eligible && actor == .jointOrDelegates) ("Reduction through $7,500. Approval by " ++ joint ++ " jointly or their delegates.") ++ combined,
     [clause (eligible && actor == .boardOnRecommendation) False
        (.instruction ("Board itself may compromise a larger principal reduction on joint recommendation of the " ++ joint ++ ".")),
      clause (active && cutoff.isSome) False (.deadline (cutoff.getD q.asOf)),
      clause (decideOffer k v q == .deemed) False (.instruction "Recommendation deemed approved upon 45 days without a decision.")],
     [clause (eligible && 750000 < reduction && reduction < 1000000) False
         (.instruction ("By resolution the board may delegate joint authority to the " ++ joint ++ ".")),
      clause (eligible && actor == .joint) False (.instruction "Joint resolution authority applies.")],
     definition]
  else if k == alcoholOffer then
    [directRow eligible "The executive director and chief counsel or their delegates may compromise a final liability." ++ combined,
     directRow active "Use this section's definitions.",
     directRow active "Board includes the State Board of Equalization and its delegates.",
     directRow active "Delegates include CDTFA.",definition]
  else [directRow eligible "The department director or delegates may compromise this final liability." ++ combined, definition]

def ordinaryBasisRows (k : CompromiseProgram) (active : Bool) (p : OfferOrigin) : List (List (Norm Effect)) :=
  let former := directRow (active && formerOwner p) "Business discontinued or transferred. No controlling interest or association with the transferred or a similar business."
  if k == .income then []
  else if k == .excise .timber then
    [[clause (active && p.discontinuedTimberHarvest) p.primaryResidenceOnTimberProperty
        (.instruction "Harvesting discontinued by the person or property owner."),
      clause (active && p.primaryResidenceOnTimberProperty) False (.review "Apply the express primary-residence exception to the timber generating property.")]]
  else if k == tobaccoOffer then
    [directRow active "Consider only the listed sources of liability.",former,
     directRow (active && p.outOfStateUntaxedTobaccoForOwnUse)
        "Own-use or consumption purchases of untaxed cigarettes or tobacco products from out-of-state vendors."]
  else [former]
def qualifiedDescription (k : CompromiseProgram) :=
  match k with
  | .sales => "Use tax of a consumer exempt from the seller's permit under §6066."
  | .excise (.program .tobacco) => "Consumer exempt from the distributor license under §30140 onward."
  | .excise (.program .phone) => "Service-user consumer exempt from §41040 registration."
  | .excise (.program .oil) => "Crude oil or petroleum products owner exempt from §46101 registration."
  | _ => "An exempt bus operator, government entity or qualified highway vehicle operator used dyed diesel on the highway."
def extendedOfferRows (k : CompromiseProgram) (q : CompromiseRecord) : List (List (Norm Effect)) :=
  let a := q.application
  let p := a.origin
  let active := offerVersionApplies k .until2028 a
  let good := qualifiedAward k .until2028 q
  let s := q.performance
  let day := compromiseDate k a
  let ends := reportingEnds day s
  let intro := directRow (active && qualifiedBasis k p)
    "A qualified final liability can be compromised despite continuing operations or connections, subject to all other requirements."
  let unreimbursed := directRow (active && unreimbursedOffer k p)
    "The agency found no evidence of collection or reimbursement for the affected transactions determined under a listed article."
  let succeeding := directRow (active && offerSuccessor k p)
    "Successor liability arising under the designated collection article qualifies."
  let buyer := directRow (active && qualifyingBuyer k p) (qualifiedDescription k)
  let hasSuccessor := (qualifyingSuccessor k).isSome
  let hasBuyer := offersBuyerRoute k
  let routes := if hasSuccessor || hasBuyer then
      [intro,unreimbursed] ++ (if hasSuccessor then [succeeding] else []) ++ (if hasBuyer then [buyer] else [])
    else [intro ++ unreimbursed]
  let repeated (who : PriorInterest) (message : String) :=
    directRow (active && repeatedCompromise who p) message
  routes ++
   [directRow (active && repeatBar p) "Do not compromise a qualified liability in the listed repeat cases.",
    repeated .directlyRecipient "Applicant received a qualified compromise of substantially similar transactions.",
    repeated .associatedTransferor "Transferor received such a compromise, retained control or association and transactions are substantially similar.",
    repeated .associatedSimilarBusiness "A controlling or associated person received such a compromise in a similar business for substantially similar transactions.",
    [clause (active && offerApproved k .until2028 q) False
         (.instruction "Agency may agree in writing to installments for up to one year including electronic transfer or another facilitating means."),
     clause (offerApproved k .until2028 q && canPayInParts s) False
         (.instruction "Written installment period is within one year.")]] ++
    (if k == alcoholOffer then [directRow active "Members of the State Board of Equalization may not participate in these compromise matters."] else []) ++
   [[clause good False (.instruction "Agency must establish sufficient-annual-income criteria. A necessary collateral agreement may allow full or partial reinstatement within five succeeding years."),
     clause (good && s.collateralNecessary) False (.instruction "May require collateral agreement to protect state interests."),
     clause (good && earnedWithinFiveYears day a.asOf s) False (.instruction "Income condition permits reinstatement to the extent allowed by the collateral agreement.")],
    [clause good False (.instruction "Timely file and pay subsequently required returns or reports for this levy through five years or earlier cessation of filing duties."),
     clause (good && ends.isSome) False (.deadline (ends.getD day)),
     clause (good && failedQualifiedTerm day a.asOf s) False (.instruction "Subsequent filing or payment was late."),
     clause (good && (ends.isNone || inconsistentObligationDates s)) False
        (.review "Check filing requirements, due dates and actual filing and payment dates.")]]
def considerationBars (k : CompromiseProgram) (active : Bool) (q : OfferApplication) :=
  let conviction := active && q.evasion.felonyEvasionConvictionUnderPartInPeriod
  let barred := directRow conviction "Felony evasion conviction under this part in the liability period bars consideration."
  if k == tobaccoOffer then
    [directRow active "Apply the statutory exclusions from consideration.",barred,
     directRow (active && tobaccoPledgeBroken q.origin) "Continued untaxed out-of-state own-use purchases after the sworn statement bar consideration."]
  else if hasEvasionLimit k then [barred] else []
def abilityAndMinimumRows (k : CompromiseProgram) (v : OfferText) (q : OfferApplication) : List (List (Norm Effect)) :=
  let f := q.means
  let d := q.debt
  let active := offerVersionApplies k v q
  let applicable := offerCanBeConsidered k v q
  let fraud := active && d.fraudOrEvasionPenaltyCents > 0
  let waiver := fraud && mayWaiveMinimum q.evasion
  [directRow applicable "Compromise requires both the financial showing and a state-interest determination.",
   directRow applicable "Applicant bears the burden of showing present capacity and future prospects.",
   [clause (applicable && meetsPresentMeans d f) False (.instruction "Offer reaches the most reasonably collectible from current assets and income."),
    clause (applicable && f.demonstratedPresentMeans) False (.cents (min d.unpaid.sum (currentMeans f)))],
   directRow (applicable && noGreaterRecovery d f) "Within a reasonable time there is no reasonable prospect of income or assets permitting greater payment.",
   directRow (applicable && f.agencyFindsInStateInterest == some true) "Agency finds acceptance in the state's best interest."] ++
  (if k == tobaccoOffer then
     [directRow (active && q.origin.outOfStateUntaxedTobaccoForOwnUse)
       "File a statement under penalty of perjury promising to stop these untaxed out-of-state purchases for own use or consumption."] else []) ++
  [directRow (active && f.agencyFindsInStateInterest == some false)
     "A negative best-interests determination is not open to administrative appeal or judicial review."] ++
  if hasEvasionLimit k then
    [[clause fraud (waiver && q.evasion.waiverGranted) (.instruction "Minimum offer equals the unpaid underlying liability plus the fraud or evasion penalty."),
      clause fraud (waiver && q.evasion.waiverGranted) (.cents (fraudMinimum d))],
     [clause waiver False (.instruction "Agency may waive the minimum solely on proven nonresponsibility with intent clearly attributable to a partner on a partnership account."),
      clause (waiver && q.evasion.waiverGranted) False (.instruction "Fraud minimum waived.")]]
  else []
end TaxLaw.StateProcedureLaw
