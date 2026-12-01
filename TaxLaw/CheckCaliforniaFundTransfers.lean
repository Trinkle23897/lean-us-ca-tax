import TaxLaw.CheckCaliforniaAgency
import TaxLaw.FundAllocation

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck Checkoff

def checkoffCaption : Fund → String
  | .seniors => "California Seniors Special Fund"
  | .dementia => "Alzheimer’s Disease and Related Dementia Voluntary Tax Contribution Fund"
  | .endangered => "Rare and Endangered Species Preservation Voluntary Tax Contribution Program"
  | .breast => "California Breast Cancer Research Voluntary Tax Contribution Fund"
  | .firefighters => "California Firefighters’ Memorial Voluntary Tax Contribution Fund"
  | .food => "Emergency Food for Families Voluntary Tax Contribution Fund"
  | .officers => "California Peace Officer Memorial Foundation Voluntary Tax Contribution Fund"
  | .cancer => "California Cancer Research Voluntary Tax Contribution Fund"
  | .supplies => "School Supplies for Homeless Children Voluntary Tax Contribution Fund"
  | .parks => "State Parks Protection Fund/Parks Pass Purchase"
  | .coast => "Protect Our Coast and Oceans Voluntary Tax Contribution Fund"
  | .animals => "Prevention of Animal Homelessness and Cruelty Voluntary Tax Contribution Fund"
  | .advocacy => "California Senior Citizen Advocacy Voluntary Tax Contribution Fund"
  | .wildlife => "Native California Wildlife Rehabilitation Voluntary Tax Contribution Fund"
  | .mental => "Mental Health Crisis Prevention Voluntary Tax Contribution Fund"
  | .als => "California ALS Research Network Voluntary Tax Contribution Fund"
  | .pediatric => "California Pediatric Cancer Research Voluntary Tax Contribution Fund"
  | .parkinson => "Parkinson’s Disease Research Voluntary Tax Contribution Fund"

def checkoffTreasury : Fund → String
  | .dementia => "California Alzheimer’s Disease and Related Dementia Research Voluntary Tax Contribution Fund"
  | .endangered => "Endangered and Rare Fish, Wildlife, and Plant Species Conservation and Enhancement Account"
  | .coast => "California Beach and Coastal Enhancement Account"
  | .parks => "State Parks Protection Fund"
  | f => checkoffCaption f

def treasuryDuty : Fund → String
  | .endangered =>
    "Despite Gov. §13340, all transfers are continuously appropriated to reimburse FTB and Controller actual direct collection and administration costs and fund Fish and Wildlife under Fish and Game §1771. The department must report online under §18873."
  | .advocacy =>
    "Succeed to all Senior Legislature Fund assets, liabilities, revenues, expenditures and references under Gov. §16346."
  | .animals =>
    "Transfer and disburse all 2015 Chapter 557 fund money under former Article 23 as last in force, even after repeal."
  | .firefighters => "Legislative intent to include on the 1993 return."
  | .officers => "Legislative intent to include on the 1999 return."
  | _ => "Receive contributions."

structure DesignationLedger where
  code : Nat
  additionalPaymentsCents : Nat
  refundDesignationsCents : Nat
  seniorCreditDesignationsCents : Nat
  designatedCentsReportedToController : Nat
  priorTransfersCents : Nat
  proposedNewTransferCents : Nat
  deriving Repr, ToJson, FromJson

inductive FundNotice where
  | seniorCredits (cents : Nat)
  | excessPaymentsAndRefunds (excessCents refundCents : Nat)
  deriving Repr, DecidableEq, ToJson

structure TreasuryTransfer where
  stateTreasuryDestination : String
  ftbMustReportToController : FundNotice
  totalCeilingFromPersonalIncomeTaxFundCents : Nat
  proposedControllerTransferWithinCeiling : Bool
  furtherDirection : String
  deriving Repr, DecidableEq, ToJson

def treasuryRun (f : Fund) (x : DesignationLedger) : Outcome TreasuryTransfer :=
  let total := x.additionalPaymentsCents + x.refundDesignationsCents
  let notice := if f == .seniors then FundNotice.seniorCredits x.seniorCreditDesignationsCents
    else .excessPaymentsAndRefunds x.additionalPaymentsCents x.refundDesignationsCents
  let cap := if f == .seniors then x.seniorCreditDesignationsCents
    else if f == .endangered then min total x.designatedCentsReportedToController else total
  ordinaryWhen (x.code == f.code) ⟨checkoffTreasury f,notice,cap,
    decide (x.proposedNewTransferCents + x.priorTransfersCents ≤ cap), treasuryDuty f⟩

def treasuryLaw (f : Fund) (x : DesignationLedger) : Outcome TreasuryTransfer → Prop :=
  effectLaw (f.code = x.code) fun a =>
    let cap := a.totalCeilingFromPersonalIncomeTaxFundCents
    let sum := x.refundDesignationsCents + x.additionalPaymentsCents
    a.stateTreasuryDestination = checkoffTreasury f ∧ a.furtherDirection = treasuryDuty f ∧
    (a.proposedControllerTransferWithinCeiling ↔ x.priorTransfersCents + x.proposedNewTransferCents ≤ cap) ∧
    ((f = .seniors ∧ cap = x.seniorCreditDesignationsCents ∧
      a.ftbMustReportToController = .seniorCredits cap) ∨
     (f ≠ .seniors ∧ a.ftbMustReportToController = .excessPaymentsAndRefunds x.additionalPaymentsCents x.refundDesignationsCents ∧
      ((f ≠ .endangered ∧ cap = sum) ∨
       (f = .endangered ∧ cap ≤ sum ∧ cap ≤ x.designatedCentsReportedToController ∧
        (cap = sum ∨ cap = x.designatedCentsReportedToController)))))

theorem treasury_agrees (f : Fund) (x : DesignationLedger) (y : Outcome TreasuryTransfer) :
    treasuryRun f x = y ↔ treasuryLaw f x y := by
  unfold treasuryRun treasuryLaw
  simp only []
  apply effect_agrees
  · simp; grind
  · rintro ⟨dest,msg,cap,b,d⟩
    rw [TreasuryTransfer.mk.injEq, bool_equivalence _ b]
    by_cases h : f = .seniors
    · simp [h]; grind
    · by_cases k : f = .endangered <;> simp [h,k] <;> grind

def sendGift (f : Fund) : Rule :=
  rule (treasuryLaw f) (treasuryRun f) (treasury_agrees f) ⟨f.code,300,700,1500,900,400,550⟩

theorem endangered_notice_limits_transfer :
    treasuryRun .endangered ⟨403,300,700,0,900,400,501⟩ =
    .ordinary ⟨checkoffTreasury .endangered,.excessPaymentsAndRefunds 300 700,900,false,treasuryDuty .endangered⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
