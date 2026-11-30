import TaxLaw.FilingPenaltyDisputes
import TaxLaw.EFilePreparerOrBusiness
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure PreparerCorrection where
  taxPreparer7701a36 : Bool
  preparedOn : Date
  liabilityYearBegan : Nat
  facts : Preparers.Position
  reportable6707A : Bool
  meets6664d2A : Bool
  listed6707A : Bool
  gross6404g2D : Bool
  dispute : TaxPenaltyContest
  deriving Repr, ToJson, FromJson
def higherPreparerFloor (p : PreparerCorrection) :=
  (p.reportable6707A && !p.meets6664d2A) || p.listed6707A || p.gross6404g2D
def statePreparerAssessment (chart : Bool) (p : PreparerCorrection) :=
  let x := {p.facts with caListedOrUndisclosedReportableOrGross := higherPreparerFloor p}
  let statute := Preparers.atRates true false x
  let table := Preparers.atRates true true x
  if chart then table else if p.liabilityYearBegan ≥ 2025 then statute
    else {statute with additionalRecklessCentsAfterPaidOrdinary := table.additionalRecklessCentsAfterPaidOrdinary}
def statePreparerRows (src : String) (p : PreparerCorrection) : Plan Effect :=
  let inTime := p.preparedOn.valid && p.preparedOn.stamp > 20110101
  let applies := inTime && p.taxPreparer7701a36
  let x := statePreparerAssessment false p
  let y := statePreparerAssessment true p
  let higher := higherPreparerFloor p
  let amounts := fun (used : Bool) (v : Preparers.Assessment) =>
    [clause used False (Effect.cents v.initialOrdinaryCents),
     clause used False (.cents v.additionalRecklessCentsAfterPaidOrdinary)]
  let penalty := applies && !x.abateAndRefundAmountsPaid
  let disputed := applies && p.dispute.sectionNumber == 19166
  let row := directRow
  let first := [
    row penalty "Section 6694 by cross-reference. Ordinary charge and willful or reckless charge net of ordinary amounts already paid." ++
      amounts penalty x ++
      [clause (penalty && x != y) False (.review "FTB 1024 yields the following alternative amounts. Verify conformity date and governing percentage.")] ++
      amounts (penalty && x != y) y ++
      row (applies && x.abateAndRefundAmountsPaid) "Abate and refund the paid assessment without limitation upon a final determination of no understatement.",
    row (applies && !higher) "Ordinary penalty minimum when applicable is $250.",
    row (applies && higher) "Ordinary minimum remains $1,000.",
    row applies "Use this state's partial-payment procedures in place of section 6694(c)."]
  ⟨src,first ++ partialPaymentRows disputed p.dispute ++
    [row inTime "Return prepared after the amending act's effective date." ++
      [clause (!inTime) False (.review "Check version in effect when prepared.")]]⟩
def challengedPreparer : PreparerCorrection :=
  ⟨true,⟨2026,3,4⟩,2025,Preparers.prepared 500 false,false,false,false,false,
    ⟨19166,⟨2026,7,1⟩,⟨2026,5,1⟩,25000,3750,⟨2026,5,21⟩,⟨2026,5,21⟩,none,none,false⟩⟩
theorem threshold_and_fee_disagreement :
    let x := challengedPreparer
    (statePreparerAssessment false x).initialOrdinaryCents = 25000 ∧
    (statePreparerAssessment true x).initialOrdinaryCents = 37500 ∧
    (statePreparerAssessment false {x with listed6707A := true}).initialOrdinaryCents = 100000 ∧
    penaltyStay x.dispute := by decide +kernel
def statePreparerProcess (src : String) (penaltyUnder : Nat) : Plan Effect :=
  let p := [19166,19167].contains penaltyUnder
  ⟨src,[directRow p "Covered preparer penalty.",directRow p "Additional to other statutory penalties.",
    directRow p "Article 3 deficiency proceedings inapplicable."]⟩

structure IndividualPreparerReturn where
  media : StatePreparer
  electronicallyFiled : Bool
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson
def filingPreparerFailure (q : IndividualPreparerReturn) :=
  q.media.dueCalendarYear ≥ 2005 && stateMagnetic q.media && !q.electronicallyFiled &&
    (!q.media.system.caDocumented8454OptOutOrReasonableCause || q.willfulNeglect)
def individualPaperRows (src : String) (returns : List IndividualPreparerReturn) : Plan Effect :=
  let penalties := returns.filter filingPreparerFailure
  ⟨src,[[clause True False (.cents (5000*penalties.length))],
    directRow (returns.any (fun x => x.media.system.caDocumented8454OptOutOrReasonableCause && !x.willfulNeglect))
      "Compliant taxpayer election or other reasonable cause shown without willful neglect.",
    directRow (returns.any (fun x => x.media.dueCalendarYear ≥ 2005)) "Count covered returns due beginning January 1, 2005."]⟩
structure EntityPaperFailure where
  media : BusinessMedia
  filedNoncompliantReturn : Bool
  groupReturnForEligibleElectingMembers : Bool
  previousFailuresOfResponsibleEntityOrGroup : Nat
  reasonableCause : Bool
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson
def entityPaperCharge (q : EntityPaperFailure) :=
  if useMediaBusiness q.media && q.media.yearBegan ≥ 2017 && q.filedNoncompliantReturn &&
    (!q.reasonableCause || q.willfulNeglect) then
    if q.previousFailuresOfResponsibleEntityOrGroup == 0 then 10000 else 50000 else 0
def entityPaperRows (src : String) (q : EntityPaperFailure) : Plan Effect :=
  let fee := entityPaperCharge q
  ⟨src,[[clause True False (.cents fee)],
    directRow (fee > 0) (if q.groupReturnForEligibleElectingMembers then "Assess the combined group only." else "Assess the entity."),
    directRow (q.media.yearBegan ≥ 2017) "Within section 19171 taxable years."]⟩
def groupPaperCase : EntityPaperFailure := ⟨entityApplicant false,true,true,1,false,false⟩
def twoPaperReturns : List IndividualPreparerReturn := [⟨caPreparer 26,false,false⟩,⟨caPreparer 26,true,false⟩]
theorem filing_medium_and_repeat_failure :
    (twoPaperReturns.filter filingPreparerFailure).length = 1 ∧
    !filingPreparerFailure ⟨caPreparer 25,false,false⟩ ∧
    entityPaperCharge groupPaperCase = 50000 ∧
    entityPaperCharge {groupPaperCase with previousFailuresOfResponsibleEntityOrGroup := 0} = 10000 ∧
    entityPaperCharge {groupPaperCase with media := entityApplicant true} = 0 := by decide +kernel
end TaxLaw.StateProcedureLaw
