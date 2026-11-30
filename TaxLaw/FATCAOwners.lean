import TaxLaw.ForeignFunds
import TaxLaw.MarketEntries
import TaxLaw.AgentLiability

namespace TaxLaw.BusinessCreditsLaw
open Lean

inductive USOwnerKind where
  | specified | traded | tradedGroup | exemptOrIRA | federal | stateLocal
  | bank | reit | ric | commonTrust | charitable664 | trust4947 | nonUS | otherException
  deriving Repr, DecidableEq, ToJson, FromJson

inductive OwnerEntity where
  | corporation | partnership | trust
  deriving Repr, DecidableEq, ToJson, FromJson

structure FatcaShare where
  kind : USOwnerKind
  voteOrProfitsBP : Nat
  valueCapitalOrBeneficialBP : Nat
  trustOwnerSubpartE : Bool
  identityAddressTINVerified : Bool
  deriving Repr, ToJson, FromJson

def reportableUS (k : OwnerEntity) (investment : Bool) (v : FatcaShare) :=
  let amount := if k == .trust then v.valueCapitalOrBeneficialBP
    else max v.voteOrProfitsBP v.valueCapitalOrBeneficialBP
  Withheld.usOwner (v.kind == .specified) (k == .trust && v.trustOwnerSubpartE)
    investment amount 10000

inductive FatcaAccount where
  | deposit | custody | nontradedInterest | otherReportable | excluded
  deriving Repr, DecidableEq, ToJson, FromJson

structure AccountEvidence where
  category : FatcaAccount
  specifiedHolder : Bool
  usOwnedForeignHolder : Bool
  allNaturalPersons : Bool
  maxAggregatedDepositBalance : Nat
  electionDisregardsSmallDeposits : Bool := false
  heldByQualifiedInstitution : Bool := false
  equivalentReporting : Bool := false
  ignoredReasonableRequest : Bool := false
  foreignLawPreventsReport : Bool := false
  requestedRequiredWaiver : Bool := false
  waiverReceived : Bool := false
  reasonablePeriodExpired : Bool := false
  alternativeReportingElection : Bool := false
  qualifiedIntermediary : Bool := false
  deriving Repr, ToJson, FromJson

def exemptSmallDeposit (a : AccountEvidence) :=
  a.category == .deposit && a.allNaturalPersons &&
    a.maxAggregatedDepositBalance ≤ 50000 && !a.electionDisregardsSmallDeposits

def accountReported (a : AccountEvidence) :=
  (a.specifiedHolder || a.usOwnedForeignHolder) && a.category != .excluded &&
    !exemptSmallDeposit a && !a.heldByQualifiedInstitution && !a.equivalentReporting

def refusedWaiver (a : AccountEvidence) := a.requestedRequiredWaiver && !a.waiverReceived
def recalcitrantFatca (a : AccountEvidence) := a.ignoredReasonableRequest || refusedWaiver a

inductive OwnerProtection where
  | ordinary | government | international | centralBank | lowRisk
  | listed | listedGroup | possessionOwned | otherNFFE
  deriving Repr, DecidableEq, ToJson, FromJson

def protectedFFI : OwnerProtection → Bool
  | .government | .international | .centralBank | .lowRisk => true
  | _ => false

structure PassiveNFFE where
  priorPassiveGross : Markets.Fraction
  weightedQuarterlyPassiveAssets : Markets.Fraction
  documented : Bool
  deriving Repr, ToJson, FromJson

def activeNFFE (v : PassiveNFFE) :=
  let i := v.priorPassiveGross
  let a := v.weightedQuarterlyPassiveAssets
  v.documented && i.valid && a.valid && 2*i.owned<i.total && 2*a.owned<a.total

structure FinancialActivity where
  foreignEntity : Bool
  possessionFIExcluded : Bool := false
  depositInstitution : Bool := false
  substantialCustody : Bool := false
  investment1471d5c : Bool := false
  financialByRegulation : Bool := false
  entity : OwnerEntity
  owners : List FatcaShare
  beneficialOwnerProtection : OwnerProtection
  lowRiskPaymentNFFE : Bool := false
  statusEvidenceAccepted : Bool
  nffeRatios : Option PassiveNFFE := none
  certifiedNoOwners : Bool := false
  ownerListCertifiedComplete : Bool := false
  agentReportedToIRS : Bool := false
  unreliable : Bool := false
  agreement : Bool := false
  terminated : Bool := false
  noUSAccountsPrescribedProcedures : Bool := false
  additionalDeemedRequirementsMet : Bool := false
  exemptComplianceClassOrIGA : Bool := false
  groupVoteAndValueBP : Nat := 0
  otherMemberControl954 : Bool := false
  deriving Repr, ToJson, FromJson

def isFinancial (v : FinancialActivity) :=
  v.depositInstitution || v.substantialCustody || v.investment1471d5c || v.financialByRegulation
def foreignBank (v : FinancialActivity) :=
  v.foreignEntity && isFinancial v && !v.possessionFIExcluded
def nonfinancialForeign (v : FinancialActivity) :=
  v.foreignEntity && !isFinancial v
def reliableOwner (v : FinancialActivity) := v.statusEvidenceAccepted && !v.unreliable
def substantialOwners (v : FinancialActivity) :=
  v.owners.filter (reportableUS v.entity v.investment1471d5c)
def foreignAccountAgreement (v : FinancialActivity) :=
  reliableOwner v && v.agreement && !v.terminated
def coveredWithoutAgreement (v : FinancialActivity) :=
  reliableOwner v && (v.exemptComplianceClassOrIGA ||
    (v.noUSAccountsPrescribedProcedures && v.additionalDeemedRequirementsMet))
def qualifyingNffeEvidence (v : FinancialActivity) :=
  reliableOwner v && (v.beneficialOwnerProtection != .ordinary || v.nffeRatios.any activeNFFE)
def certifiedOwners (v : FinancialActivity) :=
  let holders := substantialOwners v
  !holders.isEmpty && v.ownerListCertifiedComplete &&
    holders.all (·.identityAddressTINVerified) && v.agentReportedToIRS

def institutionClass (v : FinancialActivity) : Withheld.Financial :=
  if foreignBank v then
    .ffi (foreignAccountAgreement v || coveredWithoutAgreement v ||
      (reliableOwner v && protectedFFI v.beneficialOwnerProtection))
  else if nonfinancialForeign v then
    .nffe (v.lowRiskPaymentNFFE || qualifyingNffeEvidence v)
      (v.certifiedNoOwners && (substantialOwners v).isEmpty) (certifiedOwners v)
      (!reliableOwner v || (v.certifiedNoOwners && !(substantialOwners v).isEmpty))
  else .notApplicable

inductive FatcaReceipt where
  | usFDAP | interestDisregard861a1b | grossProceedsUSProperty | foreignPassthruOnly | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure FATCAPayment where
  income : Withheld.Payment
  kind : FatcaReceipt
  eciOrRegulatoryExclusion : Bool := false
  grossProceedsReliance : Bool := true
  agentControlsFunds : Bool
  holder : FinancialActivity
  account : AccountEvidence
  -- A §1471(b)(3) election for this class of payment.
  allocatedToNoncompliance : Option Nat := none
  agentNotifiedAndTreatyWaived : Bool := false
  passthruGross : Nat := 0
  passthruExposedAllocated : Nat := 0
  actualChapterFourCents : Nat
  remittedCents : Nat
  primaFacieOverpaymentCents : Nat
  informationSuppliedForRefund : Bool
  idAndPaymentTranchesEstablished : Bool
  deriving Repr, ToJson, FromJson

def fatcaCovered (p : FATCAPayment) :=
  !p.eciOrRegulatoryExclusion && match p.kind with
    | .usFDAP => p.income.domesticSource
    | .interestDisregard861a1b => true
    | .grossProceedsUSProperty => !p.grossProceedsReliance
    | .foreignPassthruOnly | .other => false

def ownerStatusRows (x : FATCAPayment) : TradeRows :=
  let v := x.holder
  let yes := fatcaCovered x
  let k := x.kind
  let s := substantialOwners v
  let n := s.length
  let trust := v.entity == .trust
  let exclude := fun kind => countIf true (v.owners.filter (fun a => a.kind == kind)).length
  [[traceIf yes "Chapter 4 definitions"],[traceIf yes "After regulatory exceptions"],
   [valueIf yes x.income.amountSubjectDollars],[traceIf (yes && k == .usFDAP) "US FDAP including OID"],
   [valueIf (yes && k == .grossProceedsUSProperty) x.income.amountSubjectDollars,
    traceIf (k == .grossProceedsUSProperty && x.grossProceedsReliance) "Apply REG-132881-17 reliance"],
   [traceIf x.eciOrRegulatoryExclusion "ECI or regulatory exception"],
   [traceIf (k == .interestDisregard861a1b) "Disregard §861(a)(1)(B)"],
   [countIf true n],[countIf (v.entity == .corporation) n],[countIf (v.entity == .partnership) n],
   [countIf trust n],[countIf trust (s.filter (·.trustOwnerSubpartE)).length],
   [countIf trust (s.filter (fun a => !a.trustOwnerSubpartE)).length],
   [ratioIf v.investment1471d5c 0 100],[exclude .specified],
   [exclude .traded],[exclude .tradedGroup],[exclude .exemptOrIRA],[exclude .federal],[exclude .stateLocal],
   [exclude .bank],[exclude .reit],[exclude .ric],[exclude .commonTrust],
   [exclude .charitable664,exclude .trust4947],[exclude .charitable664],[exclude .trust4947],
   [traceIf x.agentControlsFunds "Withholding agent"],[traceIf v.foreignEntity "Non-US entity"]]

def smallAccount (n : Nat) : AccountEvidence :=
  {category := .deposit,specifiedHolder := true,usOwnedForeignHolder := false,allNaturalPersons := true,
   maxAggregatedDepositBalance := n}

theorem small_deposit_test_is_per_holder :
    accountReported (smallAccount 50000) = false ∧ accountReported (smallAccount 50001) = true ∧
    accountReported {(smallAccount 20) with category := .custody} = true := by decide +kernel

theorem ownership_and_active_thresholds :
    reportableUS .partnership false ⟨.specified,1000,0,false,true⟩ = false ∧
    reportableUS .corporation true ⟨.specified,0,1,false,true⟩ = true ∧
    activeNFFE ⟨⟨49,100⟩,⟨50,100⟩,true⟩ = false := by decide +kernel

end TaxLaw.BusinessCreditsLaw
