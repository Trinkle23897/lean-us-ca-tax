import TaxLaw.IncomeOffenseElements
import TaxLaw.TimingStatePayments
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive PreparationTask where
  | preparesReturnOrClaim | preparesSubstantialPortion | employsCompensatedPreparer
  | mechanicalOnly | regularEmployerOrEmployersStaff | fiduciaryOnly | other
  deriving Repr, ToJson, FromJson, DecidableEq
def substantivePreparation (a : PreparationTask) :=
  a == .preparesReturnOrClaim || a == .preparesSubstantialPortion || a == .employsCompensatedPreparer
structure Endorsement where
  endorsedOrNegotiatedDirectlyOrThroughAgent : Bool
  issuedToDifferentTaxpayer : Bool
  underPart10Or11 : Bool
  bank581 : Bool
  fullAmountAtThatBankIntoTaxpayersAccountForTaxpayer : Bool
  deriving Repr, ToJson, FromJson
structure TaxRefundInstruments where
  preparation : List PreparationTask
  compensatedPreparationUnderPart10Or11 : Bool
  sameRefundCents : Nat
  advancedTaxpayerCents : Nat
  warrantsForThisRefund : List Endorsement
  caseStatus : ProsecutionStatus
  deriving Repr, ToJson, FromJson
def preparesForPayment (p : TaxRefundInstruments) :=
  p.compensatedPreparationUnderPart10Or11 && p.preparation.any substantivePreparation
def implicatedWarrants (criminal : Bool) (p : TaxRefundInstruments) :=
  if !preparesForPayment p || p.advancedTaxpayerCents ≥ p.sameRefundCents then 0 else
    (p.warrantsForThisRefund.filter fun w => w.endorsedOrNegotiatedDirectlyOrThroughAgent &&
      w.issuedToDifferentTaxpayer && w.underPart10Or11 &&
      (criminal || !(w.bank581 && w.fullAmountAtThatBankIntoTaxpayersAccountForTaxpayer))).length
def preparerWarrantRows (src : String) (p : TaxRefundInstruments) : Plan Effect :=
  let criminal := src == "19712"
  let n := implicatedWarrants criminal p
  let prepared := preparesForPayment p
  let exception := directRow (prepared && p.advancedTaxpayerCents ≥ p.sameRefundCents)
    "Advance equal to or greater than the taxpayer's refund excludes this section."
  if criminal then
    ⟨src,[yearMisdemeanor (n > 0) false 1000 p.caseStatus ++
      directRow (n > 0) "Additional to penalties elsewhere. Check separate counts and any defenses.",exception]⟩
  else
    ⟨src,[directRow prepared "Civil penalty by warrant in addition to section 19712, excluding full section 581 bank deposits for the payee." ++
        [clause prepared False (.cents (25000*n))],
      directRow prepared "Paid preparer, substantial preparer or employer of paid preparers.",
      directRow (!prepared) "These activities alone do not establish preparer status.",
      directRow (p.preparation.contains .mechanicalOnly) "Exclude mechanical assistance.",
      directRow (p.preparation.contains .regularEmployerOrEmployersStaff) "Exclude work for a regular continuous employer or its officers or employees.",
      directRow (p.preparation.contains .fiduciaryOnly) "Exclude preparation as fiduciary.",exception]⟩
def preparerRefundExample : TaxRefundInstruments :=
  ⟨[.preparesSubstantialPortion],true,560000,559999,
   [⟨true,true,true,false,false⟩,⟨true,false,true,false,false⟩],⟨true,3500,7600,false⟩⟩
theorem preparer_advance_and_bank_exclusion :
    let p := preparerRefundExample
    let paid := {p with advancedTaxpayerCents := 560000}
    let bank := {p with warrantsForThisRefund := [⟨true,true,true,true,true⟩]}
    implicatedWarrants false p = 1 ∧ implicatedWarrants true p = 1 ∧
    implicatedWarrants false paid = 0 ∧ implicatedWarrants true paid = 0 ∧
    implicatedWarrants false bank = 0 ∧ implicatedWarrants true bank = 1 ∧
    !preparesForPayment {p with preparation := [.mechanicalOnly,.fiduciaryOnly]} := by decide +kernel

structure CollectorViolation where
  notice : TrustAccountNotice
  decisionDay : Date
  endOfDueDayPassed : Bool
  collectibleTaxUncollectedWhenRequired : Bool
  showedDoubtWhetherRequired : Bool
  showedDoubtWhoMustCollect : Bool
  showedUncontrollableCause : Bool
  onlyCauseWasNoFundsImmediatelyAfterWages : Bool
  prosecution : ProsecutionStatus
  deriving Repr, ToJson, FromJson
def trustAccountFailure (q : CollectorViolation) :=
  let x := q.notice
  let passed := (depositInTrustBy x).any fun d => d.stamp < q.decisionDay.stamp ||
    (d == q.decisionDay && q.endOfDueDayPassed)
  specialCollection x && q.decisionDay.valid && x.collectible.stamp ≤ q.decisionDay.stamp &&
    (q.collectibleTaxUncollectedWhenRequired || (x.amountCents > 0 && passed && !trustDepositSatisfied x))
def trustDefense (q : CollectorViolation) : Proceedings.Duty :=
  ⟨trustAccountFailure q,q.showedDoubtWhetherRequired || q.showedDoubtWhoMustCollect,
    q.showedUncontrollableCause,q.onlyCauseWasNoFundsImmediatelyAfterWages⟩
def specialCollectorRows (src : String) (q : CollectorViolation) : Plan Effect :=
  let d := trustDefense q
  let conviction := Proceedings.noDefense d
  ⟨src,[yearMisdemeanor conviction false 5000 q.prosecution ++
      directRow conviction "Additional to other penalties for this section 19009(b) default." ++
      [clause (specialCollection q.notice && q.notice.collected.isSome && (depositInTrustBy q.notice).isNone)
        False (.review "Check collection and deposit dates and bank calendar.")],
    directRow (d.coveredDefault && !conviction) "Statutory defense applies.",
    directRow d.reasonableDoubtAboutDutyOrPersonShown "Reasonable doubt about the duty to collect or the responsible collector.",
    directRow (d.failureBeyondControlShown && !d.groundSolelyNoFundsImmediatelyAfterWages) "Failure due to circumstances beyond control.",
    directRow d.groundSolelyNoFundsImmediatelyAfterWages "Lack of funds immediately after paying wages does not itself satisfy the beyond-control defense."]⟩
def failedCollectorExample : CollectorViolation :=
  ⟨{collectorTrustExample with deposited := some ⟨2025,7,9⟩},⟨2025,7,9⟩,false,false,false,false,true,true,⟨true,200,500,false⟩⟩
theorem banking_day_and_independent_doubt :
    let p := failedCollectorExample
    Proceedings.noDefense (trustDefense p) ∧ !trustAccountFailure {p with notice := collectorTrustExample} ∧
    !Proceedings.noDefense (trustDefense {p with showedDoubtWhoMustCollect := true}) := by decide +kernel
end TaxLaw.StateProcedureLaw
