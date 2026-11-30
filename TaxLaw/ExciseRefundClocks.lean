import TaxLaw.RefundsOnLaterPayments
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive IncomeRefundDocumentQuestion where
  | ca19322 (facts : RefundForm)
  | ca6904 (facts : RefundForm)
  deriving Repr, ToJson, FromJson

def incomeRefundDocumentPlan : IncomeRefundDocumentQuestion → Plan Effect
  | .ca19322 x => refundFormRows "19322" x
  | .ca6904 x => refundFormRows "6904" x

abbrev incomeRefundDocumentRule := readPlan incomeRefundDocumentPlan
theorem incomeRefundDocument_cases (key : String) (x : IncomeRefundDocumentQuestion) (v : Judgments Effect) :
    resolve (incomeRefundDocumentRule key) x = some v ↔ permits (incomeRefundDocumentRule key) x v :=
  prescribed_effect _ _ _

inductive IncompleteFranchiseTaxQuestion where
  | ca19322x1 (facts : UnpaidIncomeTax)
  deriving Repr, ToJson, FromJson

def incompleteFranchiseTaxPlan : IncompleteFranchiseTaxQuestion → Plan Effect
  | .ca19322x1 x => incompleteClaimRows "19322.1" x

abbrev incompleteFranchiseTaxRule := readPlan incompleteFranchiseTaxPlan
theorem incompleteFranchiseTax_cases (key : String) (x : IncompleteFranchiseTaxQuestion) (v : Judgments Effect) :
    resolve (incompleteFranchiseTaxRule key) x = some v ↔ permits (incompleteFranchiseTaxRule key) x v :=
  prescribed_effect _ _ _

inductive AgencyRefundClockQuestion where
  | ca11553 (facts : RefundWindow)
  | ca30178 (facts : RefundWindow)
  | ca30362 (facts : RefundWindow)
  | ca32402 (facts : RefundWindow)
  | ca38602 (facts : RefundWindow)
  | ca40112 (facts : RefundWindow)
  | ca41101 (facts : RefundWindow)
  | ca43452 (facts : HazardRefund)
  | ca45652 (facts : RefundWindow)
  | ca46502 (facts : RefundWindow)
  | ca50140 (facts : RefundWindow)
  | ca55222 (facts : RefundWindow)
  | ca60522 (facts : RefundWindow)
  | ca9152 (facts : RefundWindow)
  | ca6902 (facts : RefundWindow)
  | ca8128 (facts : RefundWindow)
  deriving Repr, ToJson, FromJson

def agencyRefundClockPlan : AgencyRefundClockQuestion → Plan Effect
  | .ca11553 x => generalWindowRows "11553" ⟨"11553",.rail,"",[],[],none,false⟩ x
  | .ca30178 x => generalWindowRows "30178" ⟨"30178",.due,"3.5",[],[],none,false⟩ x
  | .ca30362 x => generalWindowRows "30362" ⟨"30362",.cigarette,"4",[],[],some "30208",true⟩ x
  | .ca32402 x => generalWindowRows "32402" ⟨"32402",.liquor,"6",[2, 3, 5],["32271", "32291", "32311"],some "32273",true⟩ x
  | .ca38602 x => generalWindowRows "38602" ⟨"38602",.next,"5",[2, 3, 4],[],some "38419",true⟩ x
  | .ca40112 x => generalWindowRows "40112" ⟨"40112",.next,"4",[3, 4],["40071", "40081"],some "40079",false⟩ x
  | .ca41101 x => generalWindowRows "41101" ⟨"41101",.second,"4",[3, 4],[],none,false⟩ x
  | .ca43452 x => hazardWindowRows "43452" ⟨"43452",.due,"3",[2],["43201"],some "43204",true⟩ x
  | .ca45652 x => generalWindowRows "45652" ⟨"45652",.due,"3",[2],["45201"],some "45204",true⟩ x
  | .ca46502 x => generalWindowRows "46502" ⟨"46502",.due,"3",[2, 3, 4],["46201", "46251", "46301"],some "46205",true⟩ x
  | .ca50140 x => generalWindowRows "50140" ⟨"50140",.due,"3",[2],["50113"],some "50113.2",false⟩ x
  | .ca55222 x => generalWindowRows "55222" ⟨"55222",.due,"3",[2],["55061"],some "55064",true⟩ x
  | .ca60522 x => generalWindowRows "60522" ⟨"60522",.next,"6",[2, 3, 4],["60301", "60310", "60330"],some "60317",true⟩ x
  | .ca9152 x => generalWindowRows "9152" ⟨"9152",.next,"4",[2, 3, 4],["8776", "8801", "8826"],some "8783",true⟩ x
  | .ca6902 x => generalWindowRows "6902" ⟨"6902",.next,"5",[2, 3, 4],["6481", "6511", "6536"],some "6488",true⟩ x
  | .ca8128 x => generalWindowRows "8128" ⟨"8128",.next,"5",[3, 4, 5],[],some "7676",true⟩ x

abbrev agencyRefundClockRule := readPlan agencyRefundClockPlan
theorem agencyRefundClock_cases (key : String) (x : AgencyRefundClockQuestion) (v : Judgments Effect) :
    resolve (agencyRefundClockRule key) x = some v ↔ permits (agencyRefundClockRule key) x v :=
  prescribed_effect _ _ _

inductive DeemedTimelyLaterPaymentsQuestion where
  | ca30362x2 (facts : RefundWindow)
  | ca32402x3 (facts : RefundWindow)
  | ca40112x3 (facts : RefundWindow)
  | ca41101x3 (facts : RefundWindow)
  | ca43452x3 (facts : RefundWindow)
  | ca45652x3 (facts : RefundWindow)
  | ca46502x3 (facts : RefundWindow)
  | ca50140x3 (facts : RefundWindow)
  | ca55222x3 (facts : RefundWindow)
  | ca60522x3 (facts : RefundWindow)
  | ca6902x6 (facts : RefundWindow)
  | ca9152x3 (facts : RefundWindow)
  deriving Repr, ToJson, FromJson

def deemedTimelyLaterPaymentsPlan : DeemedTimelyLaterPaymentsQuestion → Plan Effect
  | .ca30362x2 x => additionalPaymentRows "30362.2" ⟨⟨"30362",.cigarette,"4",[],[],some "30208",true⟩,"4",[(2,"30201"),(3,"30221"),(4,"30241")]⟩ x
  | .ca32402x3 x => additionalPaymentRows "32402.3" ⟨⟨"32402",.liquor,"6",[2, 3, 5],["32271", "32291", "32311"],some "32273",true⟩,"6",[(2,"32271"),(3,"32291"),(5,"32311")]⟩ x
  | .ca40112x3 x => additionalPaymentRows "40112.3" ⟨⟨"40112",.next,"4",[3, 4],["40071", "40081"],some "40079",false⟩,"4",[(3,"40071"),(4,"40081")]⟩ x
  | .ca41101x3 x => additionalPaymentRows "41101.3" ⟨⟨"41101",.second,"4",[3, 4],[],none,false⟩,"4",[(3,"41070"),(4,"41080")]⟩ x
  | .ca43452x3 x => additionalPaymentRows "43452.3" ⟨⟨"43452",.due,"3",[2],["43201"],some "43204",true⟩,"3",[(2,"43201"),(5,"43350")]⟩ x
  | .ca45652x3 x => additionalPaymentRows "45652.3" ⟨⟨"45652",.due,"3",[2],["45201"],some "45204",true⟩,"3",[(2,"45201"),(4,"45351")]⟩ x
  | .ca46502x3 x => additionalPaymentRows "46502.3" ⟨⟨"46502",.due,"3",[2, 3, 4],["46201", "46251", "46301"],some "46205",true⟩,"3",[(2,"46201"),(3,"46251"),(4,"46301")]⟩ x
  | .ca50140x3 x => additionalPaymentRows "50140.3" ⟨⟨"50140",.due,"3",[2],["50113"],some "50113.2",false⟩,"3",[(2,"50113"),(4,"50120.1")]⟩ x
  | .ca55222x3 x => additionalPaymentRows "55222.3" ⟨⟨"55222",.due,"3",[2],["55061"],some "55064",true⟩,"3",[(2,"55061"),(4,"55101")]⟩ x
  | .ca60522x3 x => additionalPaymentRows "60522.3" ⟨⟨"60522",.next,"6",[2, 3, 4],["60301", "60310", "60330"],some "60317",true⟩,"6",[(2,"60301"),(3,"60310"),(4,"60330")]⟩ x
  | .ca6902x6 x => additionalPaymentRows "6902.6" ⟨⟨"6902",.next,"5",[2, 3, 4],["6481", "6511", "6536"],some "6488",true⟩,"5",[(2,"6481"),(3,"6511"),(4,"6536")]⟩ x
  | .ca9152x3 x => additionalPaymentRows "9152.3" ⟨⟨"9152",.next,"4",[2, 3, 4],["8776", "8801", "8826"],some "8783",true⟩,"4",[(2,"8776"),(3,"8801"),(4,"8826")]⟩ x

abbrev deemedTimelyLaterPaymentsRule := readPlan deemedTimelyLaterPaymentsPlan
theorem deemedTimelyLaterPayments_cases (key : String) (x : DeemedTimelyLaterPaymentsQuestion) (v : Judgments Effect) :
    resolve (deemedTimelyLaterPaymentsRule key) x = some v ↔ permits (deemedTimelyLaterPaymentsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
