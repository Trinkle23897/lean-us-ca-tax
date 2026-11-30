import TaxLaw.FranchiseRefundCourt
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AdministrativeIncomeRefundQuestion where
  | ca19321 (facts : RefundDocket)
  | ca19323 (facts : RefundDocket)
  | ca19324 (facts : RefundDocket)
  | ca19331 (facts : RefundDocket)
  | ca19333 (facts : RefundDocket)
  | ca19334 (facts : RefundDocket)
  | ca19342 (facts : RefundDocket)
  | ca19343 (facts : RefundDocket)
  | ca19345 (facts : RefundDocket)
  | ca19346 (facts : RefundDocket)
  deriving Repr, ToJson, FromJson

def administrativeIncomeRefundPlan : AdministrativeIncomeRefundQuestion → Plan Effect
  | .ca19321 x => administrativeAppealRows "19321" false x
  | .ca19323 x => administrativeAppealRows "19323" false x
  | .ca19324 x => administrativeAppealRows "19324" false x
  | .ca19331 x => administrativeAppealRows "19331" false x
  | .ca19333 x => administrativeAppealRows "19333" false x
  | .ca19334 x => administrativeAppealRows "19334" false x
  | .ca19342 x => administrativeAppealRows "19342" true x
  | .ca19343 x => administrativeAppealRows "19343" true x
  | .ca19345 x => administrativeAppealRows "19345" true x
  | .ca19346 x => administrativeAppealRows "19346" true x

abbrev administrativeIncomeRefundRule := readPlan administrativeIncomeRefundPlan
theorem administrativeIncomeRefund_cases (key : String) (x : AdministrativeIncomeRefundQuestion) (v : Judgments Effect) :
    resolve (administrativeIncomeRefundRule key) x = some v ↔ permits (administrativeIncomeRefundRule key) x v :=
  prescribed_effect _ _ _

inductive IncomeAppealPapersQuestion where
  | ca19332 (facts : PaperRefundAppeal)
  | ca19344 (facts : PaperRefundAppeal)
  | ca19335 (facts : PaidProtest)
  deriving Repr, ToJson, FromJson

def incomeAppealPapersPlan : IncomeAppealPapersQuestion → Plan Effect
  | .ca19332 x => paperRefundAppealRows "19332" x
  | .ca19344 x => paperRefundAppealRows "19344" x
  | .ca19335 x => conversionRows "19335" x

abbrev incomeAppealPapersRule := readPlan incomeAppealPapersPlan
theorem incomeAppealPapers_cases (key : String) (x : IncomeAppealPapersQuestion) (v : Judgments Effect) :
    resolve (incomeAppealPapersRule key) x = some v ↔ permits (incomeAppealPapersRule key) x v :=
  prescribed_effect _ _ _

inductive IncomeRefundLitigationQuestion where
  | ca19347 (facts : RefundDocket)
  | ca19348 (facts : RefundDocket)
  | ca19382 (facts : RefundDocket)
  | ca19384 (facts : RefundDocket)
  | ca19385 (facts : RefundDocket)
  | ca19390 (facts : RefundDocket)
  deriving Repr, ToJson, FromJson

def incomeRefundLitigationPlan : IncomeRefundLitigationQuestion → Plan Effect
  | .ca19347 x => refundCourtRows "19347" x
  | .ca19348 x => refundCourtRows "19348" x
  | .ca19382 x => refundCourtRows "19382" x
  | .ca19384 x => refundCourtRows "19384" x
  | .ca19385 x => refundCourtRows "19385" x
  | .ca19390 x => refundCourtRows "19390" x

abbrev incomeRefundLitigationRule := readPlan incomeRefundLitigationPlan
theorem incomeRefundLitigation_cases (key : String) (x : IncomeRefundLitigationQuestion) (v : Judgments Effect) :
    resolve (incomeRefundLitigationRule key) x = some v ↔ permits (incomeRefundLitigationRule key) x v :=
  prescribed_effect _ _ _

inductive FranchiseRefundComplaintQuestion where
  | ca19383 (facts : LiteralLaw.AppliedCredit)
  | ca19387 (facts : RefundComplaint)
  | ca19388 (facts : RefundComplaint)
  | ca19389 (facts : RefundComplaint)
  deriving Repr, ToJson, FromJson

def franchiseRefundComplaintPlan : FranchiseRefundComplaintQuestion → Plan Effect
  | .ca19383 x => creditSuitRows "19383" x
  | .ca19387 x => complaintRows "19387" x
  | .ca19388 x => complaintRows "19388" x
  | .ca19389 x => complaintRows "19389" x

abbrev franchiseRefundComplaintRule := readPlan franchiseRefundComplaintPlan
theorem franchiseRefundComplaint_cases (key : String) (x : FranchiseRefundComplaintQuestion) (v : Judgments Effect) :
    resolve (franchiseRefundComplaintRule key) x = some v ↔ permits (franchiseRefundComplaintRule key) x v :=
  prescribed_effect _ _ _

inductive ResidencyChallengeQuestion where
  | ca19381 (facts : LiteralLaw.ResidenceCase)
  deriving Repr, ToJson, FromJson

def residencyChallengePlan : ResidencyChallengeQuestion → Plan Effect
  | .ca19381 x => residenceContestRows "19381" x

abbrev residencyChallengeRule := readPlan residencyChallengePlan
theorem residencyChallenge_cases (key : String) (x : ResidencyChallengeQuestion) (v : Judgments Effect) :
    resolve (residencyChallengeRule key) x = some v ↔ permits (residencyChallengeRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
