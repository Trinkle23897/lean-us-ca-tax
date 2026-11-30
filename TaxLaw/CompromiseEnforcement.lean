import TaxLaw.CompromiseAuthority
import TaxLaw.DepositedSecurity
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive RelatedOfferor where
  | taxpayer | family | taxpayersCorporation | agent | fiduciary | representative
  | individualOrEntityActingFor | directlyOrIndirectlyOwnedOrControlled
  | directlyOrIndirectlyOwnsOrControls | unrelated
  deriving Repr, DecidableEq, ToJson, FromJson
inductive RecordAct where
  | receive | withhold | destroy | mutilate | falsify | falseStatement | none
  deriving Repr, DecidableEq, ToJson, FromJson
structure OfferConduct where
  person : RelatedOfferor
  relatesToOfferOrAgreement : Bool
  concealedLiablePersonsEstateProperty : Bool
  concealedFromAgency : Bool
  concealedFromStateOfficerOrEmployee : Bool
  estateOrFinancialRecordsOfLiablePerson : Bool
  act : RecordAct
  agencyFindsConductInMakingOffer : Bool
  willful : Bool
  conviction : Bool
  investigationCents : Nat
  prosecutionCents : Nat
  deriving Repr, ToJson, FromJson
def offerPerson (k : CompromiseProgram) (p : RelatedOfferor) := k == .income || p != .unrelated
def offerRecordAct (c : OfferConduct) :=
  c.estateOrFinancialRecordsOfLiablePerson && c.act != .none
def civilConcealment (c : OfferConduct) :=
  c.concealedLiablePersonsEstateProperty && c.concealedFromAgency
def stateConcealment (c : OfferConduct) :=
  c.concealedLiablePersonsEstateProperty && c.concealedFromStateOfficerOrEmployee
def civilOfferMisconduct (k : CompromiseProgram) (c : OfferConduct) :=
  offerPerson k c.person && c.agencyFindsConductInMakingOffer && c.relatesToOfferOrAgreement &&
    (civilConcealment c || offerRecordAct c)
def felonyOfferMisconduct (k : CompromiseProgram) (c : OfferConduct) :=
  k != .income && offerPerson k c.person && c.willful && c.relatesToOfferOrAgreement &&
    (stateConcealment c || offerRecordAct c)

structure CollateralIncome where
  yearClosedOn : Date
  measuredCents : Nat
  agencyMinimumCents : Nat
  agencyOtherIncomeCriteriaMet : Bool
  deriving Repr, ToJson, FromJson
structure OfferPerformance where
  installmentAgreementWritten : Bool
  installmentStart : Option Date
  lastInstallment : Option Date
  collateralNecessary : Bool
  collateralAllowsIncomeRevival : Bool
  income : List CollateralIncome
  filingRequirementCeasedOn : Option Date
  -- FTB entries are the required returns and final liabilities covered by
  -- the demand. For a qualified award, supply required returns, reports
  -- and payments for the compromised program.
  subsequentFilingsAndPayments : List DueRecord
  complianceIncludedInAgreement : Bool
  independentTermBreached : Bool
  agreementFulfilled : Bool
  ftbNoticeDemandWithRescissionWarning : Option Date
  deriving Repr, ToJson, FromJson
def canPayInParts (p : OfferPerformance) :=
  p.installmentAgreementWritten && p.installmentStart.any (fun first => first.valid &&
    p.lastInstallment.any (fun last => last.valid && Procedure.withinMonths first 12 last))
def earnedWithinFiveYears (accepted asOf : Date) (p : OfferPerformance) :=
  p.collateralAllowsIncomeRevival && p.income.any (fun i => i.yearClosedOn.valid &&
     accepted.stamp < i.yearClosedOn.stamp && i.yearClosedOn.stamp ≤ asOf.stamp &&
     i.yearClosedOn.stamp ≤ (Procedure.months accepted 60).stamp &&
     i.agencyMinimumCents ≤ i.measuredCents && i.agencyOtherIncomeCriteriaMet)
def reportingEnds (accepted : Date) (p : OfferPerformance) : Option Date := do
  guard (accepted.valid && p.filingRequirementCeasedOn.all (fun d => d.valid && accepted.stamp ≤ d.stamp))
  return Procedure.earlier (Procedure.months accepted 60) p.filingRequirementCeasedOn
def unmetAt (record : DueRecord) (day : Date) :=
  record.fulfilled.isNone || record.fulfilled.any (fun done => done.valid && day.stamp < done.stamp)
def inconsistentObligationDates (p : OfferPerformance) :=
  p.subsequentFilingsAndPayments.any (fun r => r.kind != .otherTaxOrFeeAdministeredByBoard &&
    (!r.due.valid || r.fulfilled.any (fun d => !d.valid)))
def failedQualifiedTerm (accepted asOf : Date) (p : OfferPerformance) :=
  (reportingEnds accepted p).any (fun last => p.subsequentFilingsAndPayments.any fun r =>
    r.kind != .otherTaxOrFeeAdministeredByBoard && r.due.valid && accepted.stamp < r.due.stamp &&
    r.due.stamp ≤ last.stamp && some r.due != p.filingRequirementCeasedOn &&
    r.due.stamp < asOf.stamp && unmetAt r r.due)
def ftbCureDeadline (accepted : Date) (p : OfferPerformance) : Option Date := do
  let notice ← p.ftbNoticeDemandWithRescissionWarning
  guard (notice.valid && accepted.stamp ≤ notice.stamp)
  return California.Statute.plusDays 20 notice
def missedFtbDemand (accepted asOf : Date) (p : OfferPerformance) :=
  (ftbCureDeadline accepted p).any (fun last => last.stamp < asOf.stamp &&
   p.subsequentFilingsAndPayments.any (fun r => r.kind != .otherTaxOrFeeAdministeredByBoard &&
     r.due.valid && accepted.stamp < r.due.stamp &&
     p.ftbNoticeDemandWithRescissionWarning.any (fun d => r.due.stamp ≤ d.stamp) && unmetAt r last))

structure OfferAftermath where
  coDebtors : Nat
  jointlyAndSeverallyLiableSpouse : Bool
  refundPostedIfRejected : Bool
  disclosure : Disclosure
  violatesConfidentialityUnder : Option String
  portionApplication : FilingType
  groundsFoundForPortion : FrivolousGround
  boardDisregardsPortion : Bool
  deriving Repr, ToJson, FromJson
structure CompromiseRecord where
  application : OfferApplication
  performance : OfferPerformance
  conduct : OfferConduct
  aftermath : OfferAftermath
  deriving Repr, ToJson, FromJson
def offerApproved (k : CompromiseProgram) (v : OfferText) (q : CompromiseRecord) :=
  TraderRights.granted (decideOffer k v q.application)
def qualifiedAward (k : CompromiseProgram) (v : OfferText) (q : CompromiseRecord) :=
  offerApproved k v q && v == .until2028 && q.application.origin.seeksQualifiedCompromise
def offerTermsFailed (k : CompromiseProgram) (v : OfferText) (q : CompromiseRecord) :=
  q.performance.independentTermBreached ||
    (qualifiedAward k v q && q.performance.complianceIncludedInAgreement &&
     failedQualifiedTerm (compromiseDate k q.application) q.application.asOf q.performance)
def mayRescindOffer (k : CompromiseProgram) (v : OfferText) (q : CompromiseRecord) :=
  offerApproved k v q &&
   (civilOfferMisconduct k q.conduct || offerTermsFailed k v q ||
    (k == .income && missedFtbDemand (compromiseDate k q.application) q.application.asOf q.performance))
def suppressOfferData (k : CompromiseProgram) (privacy : String) (x : OfferAftermath) :=
  x.disclosure.subject != .other && (x.disclosure.adverseToPerson ||
      (if k == .income then x.disclosure.adverseToNationalDefense
       else x.violatesConfidentialityUnder == some privacy))
def refuseFilingPortion (x : OfferAftermath) :=
  (x.portionApplication == .compromise19443 || x.portionApplication == .installments19008) &&
    frivolousBasis x.groundsFoundForPortion
def offerRecordExample (k : CompromiseProgram) (v : OfferText) : CompromiseRecord :=
  let application := offerExample k v
  let year := application.asOf.year
  ⟨application,⟨true,some ⟨year,2,1⟩,some ⟨year+1,2,1⟩,true,true,[],none,[],true,false,false,none⟩,
    ⟨.agent,false,false,false,false,false,.none,false,false,false,0,0⟩,
    ⟨1,k == .income,true,⟨.process,true,false⟩,none,.compromise19443,⟨false,false,false,false⟩,false⟩⟩
theorem twenty_day_cure :
    let q := offerRecordExample .income .standing
    let p := {q.performance with
      ftbNoticeDemandWithRescissionWarning := some ⟨2025,3,4⟩
      subsequentFilingsAndPayments := [⟨.taxOrCollection,⟨2025,3,2⟩,some ⟨2025,3,24⟩⟩]}
    let missed := {p with subsequentFilingsAndPayments := [⟨.taxOrCollection,⟨2025,3,2⟩,some ⟨2025,3,25⟩⟩]}
    !mayRescindOffer .income .standing {q with performance := p} ∧
    mayRescindOffer .income .standing {q with performance := missed} := by decide +kernel
theorem civil_rescission_without_criminal_intent :
    let q := offerRecordExample .sales .until2028
    let c := {q.conduct with
       relatesToOfferOrAgreement := true,estateOrFinancialRecordsOfLiablePerson := true
       act := .falsify, agencyFindsConductInMakingOffer := true}
    mayRescindOffer .sales .until2028 {q with conduct := c} ∧ !felonyOfferMisconduct .sales c ∧
    felonyOfferMisconduct .sales {c with willful := true} ∧
    !felonyOfferMisconduct .income {c with willful := true} := by decide +kernel
theorem reporting_and_collateral_periods :
    let q := offerRecordExample .sales .until2028
    let p := {q.performance with
       filingRequirementCeasedOn := some ⟨2025,8,15⟩
       income := [⟨⟨2029,12,31⟩,12000000,12000000,true⟩]}
    reportingEnds ⟨2025,2,1⟩ p = some ⟨2025,8,15⟩ ∧
    earnedWithinFiveYears ⟨2025,2,1⟩ ⟨2030,2,1⟩ p ∧
    canPayInParts p ∧ !canPayInParts {p with lastInstallment := some ⟨2026,2,2⟩} :=
    by decide +kernel
theorem post_sunset_offer_obligation :
    let q := offerRecordExample .sales .until2028
    let pending := {q with
       application := {q.application with asOf := ⟨2029,5,1⟩}
       performance := {q.performance with subsequentFilingsAndPayments :=
          [⟨.reportOrReturn,⟨2029,4,30⟩,none⟩]}}
    mayRescindOffer .sales .until2028 pending ∧
    !mayRescindOffer .sales .from2028 pending ∧
    !mayRescindOffer .sales .until2028
        {pending with performance := {pending.performance with filingRequirementCeasedOn := some ⟨2029,4,1⟩}} :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
