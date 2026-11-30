import TaxLaw.OfferDecisionTerms
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw
open California (Date)

def offerOfficeName (k : CompromiseProgram) :=
  if k == .income then "Executive Officer of the Franchise Tax Board"
  else if k == alcoholOffer then "board"
  else if (qualifyingArticles k).isEmpty then "executive director of the board"
  else "director of the department"
def coDebtorRemains (k : CompromiseProgram) (v : OfferText) (q : CompromiseRecord) : Option Nat := do
  let other := if k == .income then q.aftermath.jointlyAndSeverallyLiableSpouse else q.aftermath.coDebtors > 0
  guard (offerApproved k v q && other)
  return q.application.debt.unpaid.sum - q.application.debt.offerAllocation.sum
def compromiseConsequences (k : CompromiseProgram) (v : OfferText) (privacy : String)
    (q : CompromiseRecord) : List (List (Norm Effect)) :=
  let a := q.application
  let d := a.debt
  let x := q.aftermath
  let granted := offerApproved k v q
  let refused := decideOffer k v a == .rejected
  let several := coDebtorRemains k v q
  let disclose := granted && publicReduction d > 50000
  let dispose := refused && k != .income
  [[clause (granted || refused) False (.instruction "Notify the payer of the decision in writing."),
    clause (granted && q.performance.agreementFulfilled) False (.instruction "Notify the payer in writing that the agreement has been fulfilled."),
    clause dispose False (.instruction (if x.refundPostedIfRejected then
       "At the payer's election refund the posted amount." else "At the payer's election apply the posted amount to the liability.")),
    clause dispose False (.cents d.postedCents)],
   [clause several.isSome False (.instruction (if k == .income then
       "Other jointly and severally liable spouse owes the balance after crediting the accepted offer."
       else "Reduce the other liable parties' debt by the accepted offer. Include joint, business and successor liabilities covered by this section.")),
    clause several.isSome False (.cents (several.getD 0))],
   [clause disclose False (.instruction ("File a public record in the office of the " ++ offerOfficeName k ++ " for at least one year.")),
    clause disclose False (.cents (publicReduction d))],
   directRow disclose "Record the payer's name.",
   [clause disclose False (.instruction "Record unpaid principal, penalties, additions, interest and other amounts."),
    clause disclose False (.cents d.unpaid.sum)],
   [clause disclose False (.instruction "Record the offer amount."),clause disclose False (.cents d.offerAllocation.sum)],
   directRow disclose "Summarize why compromise best serves the state.",
   [clause disclose False (.instruction "Exclude legally protected business information. Prepare no list and distribute no releases."),
    clause (disclose && suppressOfferData k privacy x) False (.instruction (if k == .income then
       "Omit this item because of harm to the taxpayer or national defense." else
       "Omit this item because of harm to the payer or the confidentiality provision at §" ++ privacy ++ ".")),
    clause (disclose && k == .excise (.program .oil) && v == .from2028) False
       (.review "Scheduled text refers to §40175. Check the operative confidentiality reference.")]]
def recordOffense := "Receiving, withholding, destruction, mutilation or falsification of a financial or estate record, or a false statement on the liable person's estate or finances."
def administrativeRescission (k : CompromiseProgram) (v : OfferText) (q : CompromiseRecord) :=
  let accepted := offerApproved k v q
  let misconduct := accepted && civilOfferMisconduct k q.conduct
  let term := accepted && offerTermsFailed k v q
  let start := compromiseDate k q.application
  let unpaid := accepted && missedFtbDemand start q.application.asOf q.performance
  let cutoff := ftbCureDeadline start q.performance
  [directRow (mayRescindOffer k v q) "Agency may rescind and restore all compromised liabilities without regard to limitations. No part of the amount offered is refunded upon rescission.",
   directRow misconduct "Agency found specified conduct by a person in making the offer.",
   directRow (misconduct && civilConcealment q.conduct) "Concealment from the agency of property of the payer's or another liable person's estate.",
   directRow (misconduct && offerRecordAct q.conduct) recordOffense] ++
  (if k == .income then [directRow (term || unpaid) "Noncompliance supplies a separate ground for rescission."] else []) ++
  [directRow term "Failure to comply with an offer term or condition."] ++
  if k == .income then
     [[clause (accepted && cutoff.isSome) False (Effect.deadline (cutoff.getD start)),
       clause unpaid False (.instruction "A subsequent required return or final liability remained unmet twenty days after FTB issued notice and demand warning of possible rescission."),
       clause (accepted && (inconsistentObligationDates q.performance ||
          (q.performance.ftbNoticeDemandWithRescissionWarning.isSome && cutoff.isNone))) False
          (.review "Check subsequent obligations and the dates of fulfillment and notice.")]]
  else []
def offenseTerms (k : CompromiseProgram) (v : OfferText) (q : CompromiseRecord) : List (List (Norm Effect)) :=
  let active := offerVersionApplies k v q.application
  let person := q.conduct.person
  let applies := active && felonyOfferMisconduct k q.conduct
  let convicted := applies && q.conduct.conviction
  [[clause applies False (.instruction "Willful specified conduct in connection with the offer, compromise or agreement constitutes a felony."),
    clause convicted False (.instruction "Fine up to $50,000, imprisonment under Penal Code §1170(h), or both. Add investigation and prosecution costs."),
    clause convicted False (.cents (q.conduct.investigationCents+q.conduct.prosecutionCents))],
    directRow (applies && stateConcealment q.conduct) "Concealment of the liable person's estate property from a state officer or employee.",
    directRow (applies && offerRecordAct q.conduct) recordOffense,
    directRow (active && offerPerson k person) "Person includes the payer, family, corporations, agents, fiduciaries, representatives, persons acting on the payer's behalf and entities connected through direct or indirect ownership or control."]
def offerVersionRows (v : OfferText) (day : Date) : List (List (Norm Effect)) :=
  match v with
  | .standing => []
  | .until2028 => [directRow true "This edition sunsets and is repealed on January 1, 2028." ++
      [clause (day.stamp ≥ 20280101) False (Effect.review "Check the later operative edition.")]]
  | .from2028 => [directRow true "This edition becomes operative January 1, 2028." ++
      [clause (day.stamp < 20280101) False (.review "Check the earlier operative edition.")]]
def compromiseEnd (k : CompromiseProgram) (v : OfferText) (q : CompromiseRecord) :=
  let day := compromiseDate k q.application
  let portion := offerVersionApplies k v q.application && refuseFilingPortion q.aftermath
  if k == .income then
    [[clause portion False (Effect.instruction "FTB may disregard the offending portion of a compromise or §19008 installment application under modified IRC §6702(b)(2)(A)."),
      clause (portion && q.aftermath.boardDisregardsPortion) False (.instruction "Treat that portion as never submitted. It receives no further administrative or judicial review.")],
     directRow (day.valid && day.stamp ≥ 19991010) "Section operative October 10, 1999, irrespective of taxable year."]
  else offenseTerms k v q ++ offerVersionRows v day
def compromiseRows (src : String) (k : CompromiseProgram) (v : OfferText)
    (privacy : String) (q : CompromiseRecord) : Plan Effect :=
  let active := offerVersionApplies k v q.application
  ⟨src,offerOpening k v q.application ++ ordinaryBasisRows k active q.application.origin ++
    (if v == .until2028 then extendedOfferRows k q else []) ++ considerationBars k active q.application ++
    abilityAndMinimumRows k v q.application ++ compromiseConsequences k v privacy q ++
    administrativeRescission k v q ++ compromiseEnd k v q⟩

theorem compromise_balance_and_posting :
    let q := offerRecordExample .income .standing
    coDebtorRemains .income .standing q = some 800300 ∧
    coDebtorRemains .income .standing {q with aftermath := {q.aftermath with jointlyAndSeverallyLiableSpouse := false}} = none ∧
    claimAt (decidePlan (compromiseRows "19443" .income .standing "" q)) 12 1 =
       some (.enacted (.cents 800000)) := by decide +kernel
end TaxLaw.StateProcedureLaw
