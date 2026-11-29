import TaxLaw.ShareholderPremium
namespace TaxLaw.SpecialTransfers
open SourceReading Procedure Merchants Lean
inductive Authority where
  | court (underDomicileAct actOfEligibleAlternate applicableStatuteStateCourt payeeStateCourt : Bool)
  | underlyingAdministrator (hasExclusiveJurisdiction : Bool)
  | other
  deriving Repr,ToJson,FromJson
structure Findings where
  beforeTransfer : Bool
  final : Bool
  noContraventionOfLawOrOrder : Bool
  bestInterestsIncludingDependents : Bool
  payeeStateHasQualifyingAct : Bool
  authority : Authority
  deriving Repr,ToJson,FromJson
def competent (o : Findings) :=
 match o.authority with
 | .underlyingAdministrator yes => yes
 | .other => false
 | .court home alternative actCourt homeCourt =>
   if o.payeeStateHasQualifyingAct then home && actCourt
   else alternative && (actCourt || homeCourt)
def conclusive (o : Findings) := o.beforeTransfer && o.final &&
   o.noContraventionOfLawOrOrder && o.bestInterestsIncludingDependents && competent o
structure Settlement where
  periodicDamagesSuitOrAgreement104a2OrCompensationAgreement104a1 : Bool
  periodicUnder130c2AB : Bool
  payorPartyOrQualifiedAssignee : Bool
  rightsTransferredDirectlyOrIndirectlyForConsideration : Bool
  creationOrPerfectionBlanketWithInsuredDepository : Bool
  redirectedOrEnforced : Bool
  subsequentTransferFollowingFactoring : Bool
  approval : Option Findings
  totalUndiscountedDollars : Nat
  paidToSellerDollars : Nat
  underlyingTaxesSatisfiedAtOriginalSettlement : Bool
  transactionDate : Date
  acquirerReceipt : Date
  factsOfTransferAndLegalFindingsEstablished : Bool
  deriving Repr,ToJson,FromJson
def factoring (x : Settlement) :=
 x.periodicDamagesSuitOrAgreement104a2OrCompensationAgreement104a1 &&
 x.periodicUnder130c2AB && x.payorPartyOrQualifiedAssignee &&
 x.rightsTransferredDirectlyOrIndirectlyForConsideration &&
 !(x.creationOrPerfectionBlanketWithInsuredDepository && !x.redirectedOrEnforced) &&
 !x.subsequentTransferFollowingFactoring
def protectedBefore (x : Settlement) := x.approval.any conclusive
def potential (x : Settlement) := (x.totalUndiscountedDollars-x.paidToSellerDollars)*40
def taxable (x : Settlement) := factoring x && !protectedBefore x
def owed (x : Settlement) := if taxable x then potential x else 0
theorem before_only (x : Settlement) (o : Findings) (c : x.approval=some o)
 (after : !o.beforeTransfer) (h : factoring x) : owed x=potential x := by
  simp_all [owed,taxable,protectedBefore,conclusive]
theorem qualified_order (x : Settlement) (h : protectedBefore x) :
  owed x = 0 := by simp [owed,taxable,h]
def discount : Article "US:5891" :=
 ⟨checked factoring protectedBefore potential (fun _=>0) owed
   (by intro x h; simp [owed,taxable,h]; split <;> simp_all)⟩
structure Invoice where
  isCoveredFactoring : Bool
  qualifiedOrderExemption : Bool
  acquirerExciseCents : Nat
  form8876NominalDue : Option Date
  preventsChangeTo72_104_130_461h : Bool
  payerExemptFrom3405Here : Bool
  deriving Repr,DecidableEq,ToJson
def assess (x : Settlement) : Except String Invoice :=
 if !x.transactionDate.valid2025 || !x.acquirerReceipt.valid2025 ||
     x.transactionDate.stamp>x.acquirerReceipt.stamp || !x.factsOfTransferAndLegalFindingsEstablished then
    .error "Verify structure, parties, state statute, jurisdiction, order and assumed same-year receipt."
 else .ok ⟨factoring x,factoring x && protectedBefore x,owed x,
    if taxable x then some (Examination.add 90 x.acquirerReceipt) else none,
    factoring x && x.underlyingTaxesSatisfiedAtOriginalSettlement,factoring x⟩
def acquiredRights (advance subsequent : Bool) : Settlement :=
 let order : Findings := ⟨advance,true,true,true,true,.court true false true true⟩
 ⟨true,true,true,true,false,false,subsequent,some order,120000,95000,true,⟨2025,7,1⟩,⟨2025,7,3⟩,true⟩
end TaxLaw.SpecialTransfers
