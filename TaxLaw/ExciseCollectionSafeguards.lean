import TaxLaw.FranchiseRightsAdministration

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open Procedure (Cause)

inductive PartnershipEvent where
  | permitApplication | licenseApplication | registrationApplication
  | permitIssued | licenseIssued | registrationIssued | timberOwnerRegistration
  | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure PartnershipAgreement where
  whenFurnished : PartnershipEvent
  writtenToAuthorityByApplicant : Bool
  allBusinessAssetsToBeHeldInPartnershipName : Bool
  deriving Repr, ToJson, FromJson
def applyPartnershipLimits (timber : Bool) (p : PartnershipAgreement) :=
  let timely := p.whenFurnished != .other && (p.whenFurnished == .timberOwnerRegistration) == timber
  Procedure.branch Procedure.partnership
    (timely && p.writtenToAuthorityByApplicant, p.allBusinessAssetsToBeHeldInPartnershipName)
def partnershipRows (src : String) (timber : Bool) (p : PartnershipAgreement) : Plan Effect :=
  let covered := applyPartnershipLimits timber p
  ⟨src,[[clause True covered (.instruction "Agency exempt from Corporations Code §16307(c),(d)."),
          clause covered False (.instruction "Apply Corporations Code §16307(c),(d).")]]⟩
theorem agreement_needs_all_assets (timber : Bool) (p : PartnershipAgreement) :
    applyPartnershipLimits timber {p with allBusinessAssetsToBeHeldInPartnershipName := false} = false := by
  simp [applyPartnershipLimits,Procedure.branch,Procedure.partnership,Procedure.all,Procedure.whenTrue]

structure IndexAdjustment where
  enforcementUnderPart : Bool
  levyExemptionUnder703010ff : Bool
  previousIndex : Nat
  currentIndex : Nat
  deriving Repr, ToJson, FromJson
def adjustLevy (i : IndexAdjustment) :=
  i.enforcementUnderPart && i.levyExemptionUnder703010ff && i.previousIndex > 0 &&
    Procedure.adjustCCPI i.currentIndex i.previousIndex
def levyAdjustmentRows (src : String) (i : IndexAdjustment) : Plan Effect :=
  ⟨src,[[clause (adjustLevy i) False
       (.instruction "Adjust the levy exemption under CCP §703.010 ff. to reflect the CCPI change."),
    clause (i.previousIndex = 0 ∨ i.currentIndex = 0) False (.review "Verify the reference adjustment and CCPI.")]]⟩
theorem levy_requires_over_five :
    adjustLevy ⟨true,true,2000,2100⟩ = false ∧
    adjustLevy ⟨true,true,2000,2101⟩ := by decide +kernel

structure StatementPeriod where
  asOf : Date
  agreementSection : String
  agreementInEffect : Bool
  beginningBalanceCents : Nat
  paymentsCents : List Nat
  endingBalanceCents : Nat
  deriving Repr, ToJson, FromJson
def statementDue (ref : String) (start : Nat) (p : StatementPeriod) :=
  p.asOf.valid && p.asOf.stamp ≥ start && p.agreementInEffect && p.agreementSection == ref
def installmentReportRows (src ref : String) (start : Nat) (p : StatementPeriod) : Plan Effect :=
  let due := statementDue ref start p
  ⟨src,[[clause due False (.instruction "Send an annual statement of opening balance, payments during the year and year-end balance."),
    clause due False (.cents p.beginningBalanceCents), clause due False (.cents p.paymentsCents.sum),
    clause due False (.cents p.endingBalanceCents)]]⟩
theorem alcoholic_start_is_earlier :
    let p : StatementPeriod := ⟨⟨2000,7,1⟩,"32389",true,9000,[1000,2000],6000⟩
    statementDue "32389" 20000701 p ∧
    statementDue "30354" 20010101 {p with agreementSection := "30354"} = false := by decide +kernel

structure Demand where
  dueAndUnpaidIncludingInterestPenaltiesOrOtherCents : Nat
  mailedToDebtor : Option Date
  warnsOfCollectionAction : Bool
  warnsOfCollectionFee : Bool
  reasonableCostCents : Nat
  proposedFeeCents : Nat
  cause : Cause
  deriving Repr, ToJson, FromJson
def costBasis (d : Demand) : Procedure.Cost :=
  ⟨d.dueAndUnpaidIncludingInterestPenaltiesOrOtherCents > 0,
   d.mailedToDebtor.filter (fun t => t.valid && d.warnsOfCollectionAction && d.warnsOfCollectionFee),
   d.reasonableCostCents,d.cause⟩
def amountPermitted (equalCost : Bool) (d : Demand) :=
  if equalCost then d.proposedFeeCents == d.reasonableCostCents
  else decide (d.proposedFeeCents ≤ d.reasonableCostCents)
def feeRequired (d : Demand) :=
  Procedure.warned (costBasis d) && (Procedure.branch Procedure.fee (costBasis d)).requireFee
def costRecoveryRows (src object : String) (equalCost : Bool) (d : Demand) : Plan Effect :=
  let warned := Procedure.warned (costBasis d)
  let satisfy := feeRequired d
  let allowed := amountPermitted equalCost d
  ⟨src,[
    [clause warned (Procedure.excused d.cause) (.instruction (if equalCost
       then "Impose a fee equal to the reasonably determined collection cost."
       else "Impose a fee no higher than the reasonably determined collection cost.")),
     clause (satisfy && allowed) False (.cents d.proposedFeeCents),
     clause (satisfy && !allowed) False (.review "Revise the proposed fee to comply with the statutory cost rule.")],
    directRow warned "No interest accrues on this fee.",
    directRow satisfy ("Collect in the same manner as any other " ++ object ++ " under this part."),
    directRow (warned && Procedure.excused d.cause) "Relieve the debtor of the fee.",
    directRow (Procedure.filingOutstanding d.cause) "File the grounds for relief with the agency under penalty of perjury.",
    directRow (d.mailedToDebtor.any (fun t => t.valid && t.year ≥ 2011)) "Within the demand mailing date window.",
    directRow satisfy ("Deposit fee revenue like any other " ++ object ++ " revenue under this part.")]⟩

def ordinaryDemand : Demand :=
  ⟨1900,some ⟨2011,1,1⟩,true,true,1100,1000,⟨false,true,false,false,false⟩⟩
theorem railroad_cost_is_exact :
    feeRequired ordinaryDemand ∧ amountPermitted true ordinaryDemand = false ∧
    amountPermitted false ordinaryDemand ∧
    feeRequired {ordinaryDemand with warnsOfCollectionFee := false} = false ∧
    feeRequired {ordinaryDemand with cause := ⟨true,true,false,true,true⟩} = false := by
  decide +kernel

structure EmployerService where
  noticeOrServiceDate : Date
  publicOrPrivateEmployer : Bool
  earningsOrderOrRelatedDocumentUnderArticle4 : Bool
  employerReturn706126 : Bool
  electronicConsent : Bool
  deriving Repr, ToJson, FromJson
def servedSince (year : Nat) (e : EmployerService) :=
  e.noticeOrServiceDate.valid && e.noticeOrServiceDate.year ≥ year
def employerAuthority (e : EmployerService) :=
  Procedure.branch Procedure.withholding
    ⟨e.publicOrPrivateEmployer && e.earningsOrderOrRelatedDocumentUnderArticle4,
      e.employerReturn706126,e.electronicConsent,true⟩
def employerServiceRows (src agency : String) (year : Nat) (e : EmployerService) : Plan Effect :=
  let current := servedSince year e
  let a := employerAuthority e
  ⟨src,[
    directRow (current && a.serviceAllowed)
       (agency ++ " may serve electronically notwithstanding CCP §§706.071, .073, .080, .101 and .105."),
    directRow (current && !e.electronicConsent) "Obtain the employer's consent before electronic service.",
    directRow (current && a.receiptAllowed)
       (agency ++ " may receive the employer's return electronically notwithstanding CCP §§706.071, .073, .080, .101, .125 and .126."),
    directRow current "Same manner, force and extent as incorporation in CCP Article 4, §706.070 ff.",
    directRow current "Notice within the applicable service-date window."]⟩
theorem return_does_not_require_service_consent :
    let e : EmployerService := ⟨⟨2022,1,1⟩,true,true,true,false⟩
    (employerAuthority e).receiptAllowed ∧ (employerAuthority e).serviceAllowed = false ∧
    servedSince 2021 e ∧ servedSince 2024 e = false := by decide +kernel

end TaxLaw.StateProcedureLaw
