import TaxLaw.PreissueConsent
namespace TaxLaw.ProtectedLaw
open Lean
-- §6039I. Companies own applicable post-transition contracts
-- during the year even if no employee is covered at year-end.
-- No name, tax identifier, policy number or address is collected.
structure InsuranceReport where
 employerOwnedApplicableDuringYear : Nat
 namesAddressesIdentifiersAndBusinessTypeReported : Bool
 employeesYearEnd : Nat
 insuredEmployeesYearEnd : Nat
 amountInForceYearEnd : Nat
 missingConsent : Nat
 reportedEmployeesInsuredFaceMissing : Option (Nat × Nat × Nat × Nat)
 filedAtPrescribedTimeAndManner : Bool
 records6039I101jKept : Bool
 deriving Repr,ToJson,FromJson
def neededFields (x : InsuranceReport) :=
 (x.employeesYearEnd,x.insuredEmployeesYearEnd,x.amountInForceYearEnd,x.missingConsent)
def noticeAnnual (x : InsuranceReport) :=
 if x.employerOwnedApplicableDuringYear=0 || x.insuredEmployeesYearEnd>x.employeesYearEnd ||
   x.missingConsent>x.insuredEmployeesYearEnd then none
 else some (x.namesAddressesIdentifiersAndBusinessTypeReported &&
    x.filedAtPrescribedTimeAndManner && x.reportedEmployeesInsuredFaceMissing==some (neededFields x),
    x.records6039I101jKept)
theorem annual_owner_fields (x : InsuranceReport) (v : Bool × Bool) :
 noticeAnnual x=some v ↔ x.employerOwnedApplicableDuringYear>0 ∧
 x.missingConsent≤x.insuredEmployeesYearEnd ∧ x.insuredEmployeesYearEnd≤x.employeesYearEnd ∧
 (v.1=true ↔ x.filedAtPrescribedTimeAndManner ∧ x.namesAddressesIdentifiersAndBusinessTypeReported ∧
            x.reportedEmployeesInsuredFaceMissing=some (neededFields x)) ∧
 v.2=x.records6039I101jKept := by
 cases v;simp [noticeAnnual];grind

-- §6050Y. Per payment or transfer, assuming the filing
-- rules under the regulations and any exceptions verified.
inductive PartyRole
 | buyer (acquisition : Acquirer)
 | issuer (bearsRiskWhenDue receivedBuyerStatement notifiedForeignTransfer : Bool) (sellerBasis72e6 : Nat)
 | payer (deathPayment previouslyReportablySold : Bool) (benefits estimatedBuyerBasis : Nat)
 deriving Repr,ToJson,FromJson
inductive Information
 | recipientsAndAcquirerAddressesIdentifiersSaleDateIssuerPolicyAndValue (cashPlusFMV : Nat)
 | sellerAddressIdentifierPolicyAndInvestment (dollars : Nat)
 | payerAndReceiversAddressesIdentifiersDateAmountEstimatedBasis (amount basis : Nat)
 deriving DecidableEq,Repr,ToJson
def forms6050 : PartyRole → Option Information
 | .buyer a => if (purchase a).1 then
       some (.recipientsAndAcquirerAddressesIdentifiersSaleDateIssuerPolicyAndValue
            (a.actuallyPaid+a.otherValuableConsideration)) else none
 | .issuer risk buyer foreign b =>
       if risk && (buyer || foreign) then some (.sellerAddressIdentifierPolicyAndInvestment b) else none
 | .payer death reportable p b => if death && reportable then
       some (.payerAndReceiversAddressesIdentifiersDateAmountEstimatedBasis p b) else none
theorem policy_reports (k : PartyRole) (v : Information) :
 forms6050 k=some v ↔ match k with
 | .buyer a => a.directlyOrIndirectlyAcquired ∧ ¬a.substantialFamilyBusinessOrFinancialRelationshipApartFromPolicy ∧
    v=.recipientsAndAcquirerAddressesIdentifiersSaleDateIssuerPolicyAndValue (a.otherValuableConsideration+a.actuallyPaid)
 | .issuer risk notified foreign b => risk=true ∧ (foreign=true ∨ notified=true) ∧
     v=.sellerAddressIdentifierPolicyAndInvestment b
 | .payer death rep p b => rep=true ∧ death=true ∧
     v=.payerAndReceiversAddressesIdentifiersDateAmountEstimatedBasis p b := by
 cases k <;> simp [forms6050,purchase,acquired] <;> grind

structure NamedStatement where
  requiredNameOnReturn : Bool
  solelyIssuerReceivingAcquirersStatement : Bool
  onlySaleValueOmitted : Bool
  writtenContactNameAddressPhoneAndAllOtherApplicableInformation : Bool
  deriving Repr,ToJson,FromJson
def soldStatement (s : NamedStatement) := if s.requiredNameOnReturn then
   some (s.writtenContactNameAddressPhoneAndAllOtherApplicableInformation &&
    (s.solelyIssuerReceivingAcquirersStatement || !s.onlySaleValueOmitted)) else none
theorem issuer_copy (s : NamedStatement) (v : Bool) :
 soldStatement s=some v ↔ s.requiredNameOnReturn ∧
 (v=true ↔ s.writtenContactNameAddressPhoneAndAllOtherApplicableInformation ∧
           (s.onlySaleValueOmitted → s.solelyIssuerReceivingAcquirersStatement)) := by
 simp [soldStatement,ExclusionLaw.sameAnswer v];grind
end TaxLaw.ProtectedLaw
