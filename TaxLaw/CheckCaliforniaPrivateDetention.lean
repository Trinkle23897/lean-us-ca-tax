import TaxLaw.CheckCaliforniaCalendarPowers
import TaxLaw.LaterOperators

namespace TaxLaw.CheckCalifornia.Amendment
open Lean StatutoryCheck California Environmental

structure DetentionAccount where
  day : Date
  operatesDetentionFacility : Bool
  operatorPrivateNongovernmental : Bool
  forProfit : Bool
  contractOrAgreementWithGovernment : Bool
  caGrossIncomeFiscalYearCents : Nat
  deriving Repr, ToJson, FromJson

def operator7320 (x : DetentionAccount) : Bool :=
  x.operatesDetentionFacility && x.operatorPrivateNongovernmental && x.forProfit &&
    x.contractOrAgreementWithGovernment

def privateOperation (x : DetentionAccount) : Prop :=
  x.contractOrAgreementWithGovernment ∧ x.forProfit ∧ x.operatorPrivateNongovernmental ∧
    x.operatesDetentionFacility

theorem operation_agrees (x : DetentionAccount) : operator7320 x ↔ privateOperation x := by
  simp [operator7320,privateOperation]; grind

structure DetentionObligations where
  part28PrivateDetentionFacilityTaxLawInForce : Bool
  cdtfaMayAdoptRulesIncludingEmergenciesUnderGov11340 : Bool
  operatorRegistersAsPrescribedWithBusinessNameAndAuthentication : Bool
  cdtfaAdministersTaxAsFeeAndOperatorAsFeepayerUnderPart30 : Bool
  annualWithAuthenticatedElectronicReturn : Annual
  deriving Repr, ToJson, DecidableEq

def detentionAccountEffect (x : DetentionAccount) : DetentionObligations :=
  let law := decide (20260929 ≤ x.day.stamp)
  let a := forYear (fiscalStart x.day) x.caGrossIncomeFiscalYearCents (operator7320 x)
  ⟨law,law,law && operator7320 x,a.applies,a⟩

def annualAssessment (x : DetentionAccount) (a : Annual) : Prop :=
  let year := if x.day.month ≥ 7 then x.day.year else x.day.year-1
  a.fiscalYearBeginning = year ∧
    (a.applies ↔ privateOperation x ∧ 2028 ≤ year) ∧
    ((a.applies ∧ a.quarterCents = x.caGrossIncomeFiscalYearCents ∧
      a.fileBy = some ⟨year+1,7,31⟩) ∨ (¬a.applies ∧ a.quarterCents = 0 ∧ a.fileBy = none))

theorem annual_agrees (x : DetentionAccount) (a : Annual) :
    forYear (fiscalStart x.day) x.caGrossIncomeFiscalYearCents (operator7320 x) = a ↔
      annualAssessment x a := by
  rcases a with ⟨s,t,c,d⟩
  unfold forYear fiscalStart annualAssessment
  simp only [Annual.mk.injEq,←operation_agrees]
  rw [bool_equivalence _ t]
  simp
  grind

def detentionRun (x : DetentionAccount) : Outcome DetentionObligations :=
  recordWhen true x.day.valid "Supply an actual calendar date." (detentionAccountEffect x)

def detentionLaw (x : DetentionAccount) : Outcome DetentionObligations → Prop :=
  recordLaw True x.day.valid "Supply an actual calendar date." fun a =>
    (a.part28PrivateDetentionFacilityTaxLawInForce ↔ 20260929 ≤ x.day.stamp) ∧
    a.cdtfaMayAdoptRulesIncludingEmergenciesUnderGov11340 = a.part28PrivateDetentionFacilityTaxLawInForce ∧
    (a.operatorRegistersAsPrescribedWithBusinessNameAndAuthentication ↔
      privateOperation x ∧ a.part28PrivateDetentionFacilityTaxLawInForce) ∧
    a.cdtfaAdministersTaxAsFeeAndOperatorAsFeepayerUnderPart30 = a.annualWithAuthenticatedElectronicReturn.applies ∧
    annualAssessment x a.annualWithAuthenticatedElectronicReturn

theorem detention_agrees (x : DetentionAccount) (y : Outcome DetentionObligations) :
    detentionRun x = y ↔ detentionLaw x y := by
  apply record_agrees
  · simp
  · rfl
  · rintro ⟨l,g,o,f,a⟩
    simp only [detentionAccountEffect,DetentionObligations.mk.injEq,←annual_agrees,←operation_agrees]
    rw [bool_equivalence _ l, bool_equivalence _ o]
    simp
    grind

def detentionExample : DetentionAccount := ⟨⟨2025,12,31⟩,true,true,true,true,240001⟩
def detention : Rule := rule detentionLaw detentionRun detention_agrees detentionExample

theorem annual_start_and_first_due :
    detentionRun detentionExample =
      .ordinary ⟨false,false,false,false,⟨2025,false,0,none⟩⟩ ∧
    detentionRun {detentionExample with day := ⟨2028,6,30⟩} =
      .ordinary ⟨true,true,true,false,⟨2027,false,0,none⟩⟩ ∧
    detentionRun {detentionExample with day := ⟨2028,7,1⟩} =
      .ordinary ⟨true,true,true,true,⟨2028,true,240001,some ⟨2029,7,31⟩⟩⟩ := by decide +kernel

structure DetentionReceipts where
  fiscalYearStartingJuly : Nat
  grossTaxReceiptsCents : Nat
  refundsCents : Nat
  departmentalAdministrationAndCollectionCents : Nat
  ab2465Enacted : Option Bool
  appropriatedForImmigrationRelatedServices : Bool
  deriving Repr, ToJson, FromJson

structure DueProcessForAll where
  accountEstablishedByGov7300_3 : Bool
  netDepositCents : Nat
  maySpendForImmigrationRelatedServices : Bool
  deriving Repr, ToJson, DecidableEq

def receiptsNeed := "Verify enactment of AB 2465 and reconcile refunds and CDTFA expense reimbursements."

def detentionReceiptsRun (x : DetentionReceipts) : Outcome DueProcessForAll :=
  let costs := x.refundsCents + x.departmentalAdministrationAndCollectionCents
  recordWhen (x.fiscalYearStartingJuly ≥ 2028) (x.ab2465Enacted.isSome && costs ≤ x.grossTaxReceiptsCents)
    receiptsNeed ⟨x.ab2465Enacted.getD false,x.grossTaxReceiptsCents-costs,
      x.appropriatedForImmigrationRelatedServices⟩

def detentionReceiptsLaw (x : DetentionReceipts) : Outcome DueProcessForAll → Prop :=
  recordLaw (2028 ≤ x.fiscalYearStartingJuly)
    (x.refundsCents + x.departmentalAdministrationAndCollectionCents ≤ x.grossTaxReceiptsCents ∧
      x.ab2465Enacted ≠ none) receiptsNeed fun a =>
    (a.accountEstablishedByGov7300_3 ↔ x.ab2465Enacted = some true) ∧
    a.netDepositCents = x.grossTaxReceiptsCents-x.departmentalAdministrationAndCollectionCents-x.refundsCents ∧
    a.maySpendForImmigrationRelatedServices = x.appropriatedForImmigrationRelatedServices

theorem receipts_agree (x : DetentionReceipts) (y : Outcome DueProcessForAll) :
    detentionReceiptsRun x = y ↔ detentionReceiptsLaw x y := by
  apply record_agrees
  · simp
  · cases x.ab2465Enacted <;> simp
  · rintro ⟨a,n,p⟩
    simp only [DueProcessForAll.mk.injEq]
    rw [bool_equivalence _ a]
    cases x.ab2465Enacted <;> simp <;> grind

def detentionRevenue : Rule := rule detentionReceiptsLaw detentionReceiptsRun receipts_agree
  ⟨2025,0,0,0,some false,false⟩

theorem funds_and_appropriation :
    detentionReceiptsRun ⟨2028,2500,300,50,some true,false⟩ = .ordinary ⟨true,2150,false⟩ ∧
    detentionReceiptsRun ⟨2028,2500,300,50,none,true⟩ = .needs receiptsNeed := by decide +kernel

end TaxLaw.CheckCalifornia.Amendment
