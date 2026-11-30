import TaxLaw.AmnestyFollowupDay
namespace TaxLaw.TraderRights
open SourceReading Procedure Merchants
structure Program where
  periodBegan : Date
  alternativeAuthorizedInterval : Option (Date × Date)
  application : Date
  eligibleAndCompletedSignedUnderPerjury : Bool
  bankruptcyWithoutCourtOrder : Bool
  alreadyNotifiedInvestigationOrCaseOnOpeningDate : Bool
  incomeInvestigationAsOfFebruary1OrExcludedShelter : Bool
  returnsCompletedBy : Date
  allTaxesAndInterestIncludingApplicableProposalPaidOrInstallmentRequestedBy : Date
  incomePaidWithin19101NoticeGrace : Bool
  installment : Bool
  agreementFinalDueAndPaidByJune302006 : Bool
  materialOrOtherNoncomplianceWithoutReasonableCauseFinding : Bool
  eligibleUnpaidPenalty : Nat
  eligibleUnpaidFee : Nat
def interval (q : Program) := q.alternativeAuthorizedInterval.getD (⟨2005,2,1⟩,⟨2005,3,31⟩)
def inWindow (q : Program) :=
  let (a,b) := interval q
  a.stamp ≤ q.application.stamp && q.application.stamp ≤ b.stamp && b.stamp ≤ 20050630 &&
    q.periodBegan.year < 2003
def canApply (income : Bool) (q : Program) :=
  let end60 := StateProcedureLaw.amnestyFollowup (interval q).2
  inWindow q && q.eligibleAndCompletedSignedUnderPerjury && !q.bankruptcyWithoutCourtOrder &&
   q.returnsCompletedBy.stamp ≤ end60.stamp &&
   (q.allTaxesAndInterestIncludingApplicableProposalPaidOrInstallmentRequestedBy.stamp ≤ end60.stamp ||
     (income && !q.installment && q.incomePaidWithin19101NoticeGrace))
def failedPlan (q : Program) := q.installment &&
   (!q.agreementFinalDueAndPaidByJune302006 || q.materialOrOtherNoncomplianceWithoutReasonableCauseFinding)
def protectedAmount (income : Bool) (q : Program) :=
  canApply income q && !q.alreadyNotifiedInvestigationOrCaseOnOpeningDate &&
    !(income && q.incomeInvestigationAsOfFebruary1OrExcludedShelter)
def allowedRelief (income : Bool) := direct (protectedAmount income) (fun q =>
   (if failedPlan q then 0 else q.eligibleUnpaidPenalty + (if income then q.eligibleUnpaidFee else 0),
    failedPlan q,if income then
      "Bar prosecution for covered original nonreporting, underreporting or nonpayment. No recovery of previously paid penalties or fees."
    else "Bar prosecution for covered original nonreporting or underreporting. No recovery of previously paid penalties."))
def enrollment (income : Bool) := onFacts (fun q : Program =>
  (canApply income q,failedPlan q,
    if income then none else some (months (quarterDue q.periodBegan) 120),
    if income then "FTB may assess the later difference without invalidating waiver" else
      "Subsequent deficiency under (c) has double penalty. Action limited to omitted difference. Existing waiver survives."))
def operate : Article "CA:7070" := ⟨triggered "Develop and administer program for Part 1 taxpayers"⟩
def personalProgram : Article "CA:19730" := ⟨triggered "FTB must administer for Part 10 and Part 11 taxpayers"⟩
def salesInterval : Article "CA:7071" := ⟨onFacts inWindow⟩
def incomeInterval : Article "CA:19731" := ⟨onFacts inWindow⟩
def salesAmnesty : Article "CA:7072" := ⟨allowedRelief false⟩
def incomeAmnesty : Article "CA:19732" := ⟨allowedRelief true⟩
def enterSales : Article "CA:7073" := ⟨enrollment false⟩
def enterIncome : Article "CA:19733" := ⟨enrollment true⟩
theorem closed_amnesty (x : Program) (recent : x.application.stamp > 20050630) (income : Bool) :
    protectedAmount income x = false := by
  simp only [protectedAmount,canApply,inWindow]; grind
end TaxLaw.TraderRights
