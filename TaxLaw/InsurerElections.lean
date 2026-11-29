import TaxLaw.RiskAndPremium
namespace TaxLaw.BondLaw
open Lean
open EnterpriseLaw (reported)
structure Transitory where
 firstOfYear : Nat
 finalDay : Nat
 assessmentOrRefundOpen : Bool
 stillDisputingDividendsOrRelatedExpense : Bool
 dueDayAfterAct : Int
 deriving Repr,FromJson,ToJson
def oldCarrierYear (t : Transitory) :=
 t.firstOfYear<20040101 && t.finalDay≥19971201
structure FiledElection where
 forYear : Transitory
 daysAfterAct : Nat
 expressWithGroupIncludingAmountsReportedAndRemitted : Bool
 deriving Repr,FromJson,ToJson
def priorElection (x : List FiledElection) :=
 x.any (fun a=>oldCarrierYear a.forYear && a.daysAfterAct≤180 && a.expressWithGroupIncludingAmountsReportedAndRemitted)
theorem one_return_binds (x : List FiledElection) (v : Bool) :
 some (priorElection x)=some v ↔ (v ↔ ∃ a∈x, a.expressWithGroupIncludingAmountsReportedAndRemitted ∧
 a.daysAfterAct≤180 ∧ a.forYear.firstOfYear<20040101 ∧ 19971201≤a.forYear.finalDay) := by
 simp [priorElection,oldCarrierYear,ExclusionLaw.sameAnswer v];grind
-- On an irrevocable election: bar excess refunds in this
-- period, apply to open returns/disputes, and determine date,
-- if any, by which remittance and filing are agreed.
def earlierYears (t : Transitory) :=
 let b:=oldCarrierYear t
 (b,b && (t.assessmentOrRefundOpen || t.stillDisputingDividendsOrRelatedExpense),
 if b && t.assessmentOrRefundOpen then some (max 180 t.dueDayAfterAct.toNat) else none)
theorem amend_if_open (t : Transitory) (v : Bool × Bool × Option Nat) :
 some (earlierYears t)=some v ↔
 if oldCarrierYear t then v.1 ∧ (v.2.1 ↔ t.stillDisputingDividendsOrRelatedExpense ∨ t.assessmentOrRefundOpen) ∧
 (if t.assessmentOrRefundOpen then v.2.2=some (if t.dueDayAfterAct>180 then t.dueDayAfterAct.toNat else 180)
 else v.2.2=none) else v=(false,false,none) := by
 rcases v with ⟨a,b,c⟩;simp [earlierYears];grind
structure InsurerPayment where
 firm : Insurers
 earlyEligibleReturnUnderIrrevocableElection : Bool
 constitutionalInsurerIncludingOutOfState : Bool
 corporateRecipient : Bool
 eachClassDirectOrIndirectAtPayment : List (Nat × Nat)
 insurerMemberExposure? : Option Members
 dividend : Nat
 deriving Repr,FromJson,ToJson
def coveredYear (x : InsurerPayment) := x.firm.startYear≥2004 || x.earlyEligibleReturnUnderIrrevocableElection
def holdsEnough (s : Nat × Nat) := decide (5*s.1≥4*s.2)
def entitledPayment (x : InsurerPayment) :=
 x.constitutionalInsurerIncludingOutOfState && x.corporateRecipient && x.eachClassDirectOrIndirectAtPayment.all holdsEnough
def usablePayment (x : InsurerPayment) :=
 coveredYear x && computed x.firm &&
 !x.insurerMemberExposure?.any (fun i=> !memberData i) &&
 !x.eachClassDirectOrIndirectAtPayment.isEmpty &&
 x.eachClassDirectOrIndirectAtPayment.all (fun s=>s.2>0 && s.1≤s.2)
def adjustedDividend (x : InsurerPayment) :=
 x.dividend*(1-affiliateShare x.insurerMemberExposure?)*dividendWeight x.firm
def insurerDRD (x : InsurerPayment) :=
 if !usablePayment x then none else
 let d:Rat:=if entitledPayment x then adjustedDividend x else 0
 let percent:Rat:=if x.firm.startYear<2008 then 4/5 else 17/20
 some (reported (percent*d),x.firm.startYear<2004 && x.earlyEligibleReturnUnderIrrevocableElection)
-- Second field signals §24410(b)(5) protection from §24425
-- only of the amount of this election's dividend deduction.
theorem every_class (x : InsurerPayment) (v : QMoney × Bool) :
 insurerDRD x=some v ↔ usablePayment x ∧ (v.2 ↔ x.firm.startYear<2004 ∧ x.earlyEligibleReturnUnderIrrevocableElection) ∧
 (if x.constitutionalInsurerIncludingOutOfState ∧ x.corporateRecipient ∧
       (∀ s∈x.eachClassDirectOrIndirectAtPayment,100*s.1≥80*s.2) then
      v.1=reported ((if x.firm.startYear≥2008 then 17/20 else 4/5)*adjustedDividend x)
  else v.1=reported 0) := by
 have h (s : Nat × Nat) : holdsEnough s ↔ 100*s.1≥80*s.2 := by simp [holdsEnough];omega
 have t: entitledPayment x ↔ x.constitutionalInsurerIncludingOutOfState ∧ x.corporateRecipient ∧
       (∀ s∈x.eachClassDirectOrIndirectAtPayment,100*s.1≥80*s.2) := by
     simp [entitledPayment,List.all_eq_true,h,and_assoc]
 simp only [←t]
 clear h t
 rcases v with ⟨a,b⟩
 cases e:entitledPayment x <;> simp [insurerDRD,e] <;>grind
def insurerDividend (shares : Nat) : InsurerPayment :=
 ⟨onlyOne 35000,false,true,true,[(4,5),(shares,100000)],some casualtyGroup,100000⟩
end TaxLaw.BondLaw
