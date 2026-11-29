import TaxLaw.PenaltyWindow
namespace TaxLaw.BillPayment
open SourceReading Procedure Merchants Lean
structure Difference where
 amountDue : Nat
 paid : Nat
 boardResolvedAndFundUsed : Bool
 choosesNoCollection : Bool
 overageAccountUsed : Bool
 largeExcessRefundApproved : Bool
 sameParcelAndObligor : Bool
 collectorAppliesRefund : Bool
 otherDelinquentDue : Nat
 deriving ToJson,FromJson,Repr
structure Balance where
 fundCredit : Nat
 debtStillDue : Nat
 allowedNoAction : Bool
 retainedInOverage : Nat
 refundNotice : Bool
 pendingRefundClaim : Nat
 refundOffset : Nat
 repayCents : Nat
 deriving Repr,ToJson,DecidableEq
def amounts (q : Difference) :=
 let short := q.amountDue-q.paid
 let over := q.paid-q.amountDue
 let credit := if short≤2000 && q.boardResolvedAndFundUsed then short else 0
 let rest := short-credit
 let retained := if over≤2000 && q.overageAccountUsed then over else 0
 let pending := if over>2000 && !q.largeExcessRefundApproved then over else 0
 let payable := over-retained-pending
 let offset := if q.sameParcelAndObligor && q.collectorAppliesRefund
               then min q.otherDelinquentDue payable else 0
 Balance.mk credit rest (rest>0 && rest≤2000 && q.choosesNoCollection)
  retained (over>2000) pending offset (payable-offset)
theorem no_debt_release (d : Difference) (b : Bool) :
 (amounts {d with choosesNoCollection:=b}).debtStillDue = (amounts d).debtStillDue := rfl
theorem fund_conservation (q : Difference) :
 let b := amounts q
 q.paid+b.debtStillDue+b.fundCredit =
  q.amountDue+b.repayCents+b.retainedInOverage+b.pendingRefundClaim+b.refundOffset := by
 simp only [amounts]
 split <;> split <;> split <;> split <;> simp_all <;> omega
def balanceCase (paid : Nat) : Difference :=
 ⟨90000,paid,false,true,true,false,true,true,500⟩
def feeWithNotice (sentSep1 listAll exclusive issuedFirstFive adopted : Bool) (cost : Nat) :=
 if sentSep1 && listAll && exclusive && issuedFirstFive && adopted then some cost else none
def thirdPartyBill : Article "CA:2610.6" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (sentAuthorized,infoCopyIdentifiesOriginalAndDisclaimsBill) := q
    !sentAuthorized || infoCopyIdentifiesOriginalAndDisclaimsBill)⟩
def chargesPrinted : Article "CA:2611" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (delinquency,costs,redemptionPenalty,fee) := q
    delinquency && costs && redemptionPenalty && fee)⟩
def dischargeFiling : Article "CA:2611.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (countyCollectorDue,verified,govCodeCompliant) := q
    countyCollectorDue && verified && govCodeCompliant)⟩
def dischargeContent : Article "CA:2611.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (nature,liableAndAmount,estimate,otherReasons,detailedWaiver) := q
    nature && liableAndAmount && estimate && (otherReasons || detailedWaiver))⟩
def orderAmount : Article "CA:2611.3" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (discharged,officerCharge,amount) := q
    if discharged then officerCharge-amount else officerCharge)⟩
def deferOnly : Article "CA:2611.4" :=
  ⟨onFacts (fun q : Difference => ((amounts q).allowedNoAction,(amounts q).debtStillDue))⟩
def fund : Article "CA:2611.5" :=
  ⟨onFacts amounts⟩
def schoolDisclosure : Article "CA:2611.6" :=
  ⟨onFacts (fun q : Nat × Bool × Nat × Bool =>
    let (year,offersExemption,lead,informedBillOrStatement) := q
    year<2020 || !(offersExemption && lead≥90) || informedBillOrStatement)⟩
def consolidate : Article "CA:2611.7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Nat =>
    let (writtenSep1,listedAll,oneNamed,firstFive,adopted,cost) := q
    feeWithNotice writtenSep1 listedAll oneNamed firstFive adopted cost)⟩
def markDefault : Article "CA:2612" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (priorDefault,writtenNotice) := q
    !priorDefault || writtenNotice)⟩
def separateBills : Article "CA:2612.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (defaultAndNotDelinquent,mustIssueTwo) := q
    !defaultAndNotDelinquent || mustIssueTwo)⟩
def substitute : Article "CA:2612.6" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (replacedSeparateDescriptionsValues,recomputedTaxPenalty,notifiedCollector) := q
    replacedSeparateDescriptionsValues && recomputedTaxPenalty && notifiedCollector)⟩
def place : Article "CA:2613" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (atOffice,otherAuthorizedByTimelyOrder,countyOptionRetained) := q
    atOffice || (otherAuthorizedByTimelyOrder && countyOptionRetained))⟩
def entryOnRoll : Article "CA:2614" :=
  ⟨onFacts (fun q : Date × Option Date =>
    let (paid,recordedOpposite) := q
    recordedOpposite == some paid)⟩
def lists : Article "CA:2614.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (supervisorResolution,machineListsFactAndDate) := q
    supervisorResolution && machineListsFactAndDate)⟩
def receipt : Article "CA:2615" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (cash,requestedAtPayment) := q
    cash || requestedAtPayment)⟩
def ineligibilityNotice : Article "CA:2615.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (taxBill,priorHomeowner,transferredSinceLien,priorYearClaim,_received,nowIneligible) := q
    (taxBill && ((priorHomeowner && !transferredSinceLien) || priorYearClaim),nowIneligible))⟩
def assistanceNotice : Article "CA:2615.6" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (taxBill,programsFundedOnLien) := q
    taxBill && programsFundedOnLien)⟩
def notify : Article "CA:2635" :=
  ⟨onFacts (fun q : Difference => (amounts q).refundNotice)⟩
def applyDelinquency : Article "CA:2635.5" :=
  ⟨onFacts (fun q : Difference => (amounts q).refundOffset)⟩
end TaxLaw.BillPayment
