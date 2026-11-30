import TaxLaw.EducationAccountConditions
namespace TaxLaw.EntityIncomeLaw
open Lean

/-- Distinguish an annual information return from the small-entity
    electronic notice. An electronic notice counts for automatic
    revocation but is outside the monetary penalties. -/
def returnTests (q : TaxExempt.Annual) :=
    TaxExempt.informationReturn q.excludedClass
          (q.privateFoundation || q.charitableTrust4947) q.receipts

def expectedRemoval (z : TaxExempt.Annual) :=
    z.precedingConsecutiveRequiredReturnsOrNoticesUnfiled≥2 &&
      z.failureForCurrentAfterDueDate && returnTests z != .none

theorem annual_default (x : TaxExempt.Annual) (v : TaxExempt.AnnualFinding) :
    some (TaxExempt.reporting x)=some v ↔
      v.information=returnTests x ∧
      v.organizationPenaltyOnDemand=(if v.information = .full199 ∧ ¬x.reasonableCause
        then min 40 (5*x.monthsOrPartsAfterExtension) else 0) ∧
      v.aggregatePersonalPenaltyOnDemand=(if v.information = .full199 ∧ x.privateFoundation ∧
         ¬x.personalReasonableCause then min 25 (5*x.demandMonthsPrivateFoundation) else 0) ∧
      v.revocationByThirdDueDate=expectedRemoval x ∧
      (v.canSeekRetroactiveReasonableCauseReinstatement ↔ v.revocationByThirdDueDate ∧ x.reasonableCause) ∧
      v.agRevocationDay=TaxExempt.revocationDay x.agEnforcement := by
    cases v; simp [TaxExempt.reporting,returnTests,expectedRemoval];grind

theorem electronic_notice_excludes_monetary_penalties (q : TaxExempt.Annual)
    (s : returnTests q = .canUse199N) :
     (TaxExempt.reporting q).organizationPenaltyOnDemand=0 ∧
     (TaxExempt.reporting q).aggregatePersonalPenaltyOnDemand=0 := by
    unfold returnTests at s
    simp [TaxExempt.reporting,s]

inductive AdditionalItem where
  | grossReceiptsDisbursements | otherByRegulation | keepRecordsAndRequiredSwornStatements
  | expensesAttributableToGross | exemptDisbursements | openingBalanceSheet
  | contributionsAndMajorContributors | managersAndHighlyPaidEmployeeIdentities
  | compensationAndOtherPayments | advocacyAndGrassrootsActualAndNontaxable
  | diversionOrMisallocationDisclosures | qualifiedDisasterRelief
  | controlledEntityInterestRoyaltiesAnnuitiesRentsLoansAndTransfers
  | electronicIdentityNamesAddressesWebsiteTINOfficerAndBasis | terminationNotice
  deriving Repr,ToJson,FromJson,DecidableEq

structure RequestedDetails where
   annualReturnApplies : Bool
   smallGrossReceiptExceptionIncludingBoardPermitted : Bool
   terminating : Bool
   organization23701d : Bool
   controllingOrganization512b13 : Bool
   electionEffective : Bool
   ftbRequiresSpecifiedTransfersAndRelations : Bool
   item : AdditionalItem
   deriving Repr,ToJson,FromJson

def requiredDetail (q : RequestedDetails) : Bool :=
   match q.item with
    | .electronicIdentityNamesAddressesWebsiteTINOfficerAndBasis =>
       q.smallGrossReceiptExceptionIncludingBoardPermitted
    | .terminationNotice => q.smallGrossReceiptExceptionIncludingBoardPermitted && q.terminating
    | .grossReceiptsDisbursements | .otherByRegulation | .keepRecordsAndRequiredSwornStatements =>
        q.annualReturnApplies
    | .controlledEntityInterestRoyaltiesAnnuitiesRentsLoansAndTransfers =>
       q.annualReturnApplies && q.controllingOrganization512b13
    | .advocacyAndGrassrootsActualAndNontaxable =>
       q.annualReturnApplies && q.organization23701d && q.electionEffective
    | .diversionOrMisallocationDisclosures =>
       q.annualReturnApplies && q.organization23701d && q.ftbRequiresSpecifiedTransfersAndRelations
    | _ => q.annualReturnApplies && q.organization23701d

def prescribedData (q : RequestedDetails) :=
   (q.smallGrossReceiptExceptionIncludingBoardPermitted ∧
       (q.item = .electronicIdentityNamesAddressesWebsiteTINOfficerAndBasis ∨
        (q.item = .terminationNotice ∧ q.terminating))) ∨
   (q.annualReturnApplies ∧
       (q.item∈[.grossReceiptsDisbursements,.otherByRegulation,.keepRecordsAndRequiredSwornStatements] ∨
        (q.item = .controlledEntityInterestRoyaltiesAnnuitiesRentsLoansAndTransfers ∧ q.controllingOrganization512b13) ∨
        (q.organization23701d ∧
          (q.item∈[.expensesAttributableToGross,.exemptDisbursements,.openingBalanceSheet,
             .contributionsAndMajorContributors,.managersAndHighlyPaidEmployeeIdentities,.compensationAndOtherPayments,
             .qualifiedDisasterRelief] ∨
            (q.item = .advocacyAndGrassrootsActualAndNontaxable ∧ q.electionEffective) ∨
            (q.item = .diversionOrMisallocationDisclosures ∧ q.ftbRequiresSpecifiedTransfersAndRelations)))))

theorem annual_disclosures (q : RequestedDetails) (v : Bool) :
    some (requiredDetail q)=some v ↔ (v ↔ prescribedData q) := by
    cases h : q.item <;> simp [requiredDetail,prescribedData,h] <;> grind
end TaxLaw.EntityIncomeLaw
