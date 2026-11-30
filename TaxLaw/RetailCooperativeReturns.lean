import TaxLaw.MutualReturnDeductions
namespace TaxLaw.CompanyGroupLaw
open Lean
open Patron (Notice)
open California (Date)

/-- Assume a principal line of business or a single legally
    determined classification of mixed sales. -/
inductive PrincipalSales where
   | noneOrIrregular | farmProduce | water | tangible
   | food (inFoodTrade has6066Permit resalePlan uncertain : Bool)
   deriving Repr,ToJson,FromJson,DecidableEq

def consumerMarket : PrincipalSales → Bool
   | .food trading permit resale unknown => !(trading && permit && (resale || unknown))
   | .tangible => true
   | _ => false

theorem food_and_permit (k : PrincipalSales) (v : Bool) :
    some (consumerMarket k)=some v ↔
     (v ↔ match k with
         | .tangible => True
         | .food a b c d => ¬a ∨ ¬b ∨ (¬c ∧ ¬d)
         | _ => False) := by
     rw [Option.some.injEq,Bool.eq_iff_iff];cases k <;> simp [consumerMarket] <;> grind

structure Store where
   corporation12200 : Bool
   gasProducer3001 : Bool
   sales : PrincipalSales
   writtenInAdvance : Bool
   earnedAndRatable : Bool
   allocated : Date
   notified : Date
   returnDueWithExtensions : Date
   certificationFiledAsPrescribed : Bool
   refundPaidOrAccrued : Nat
   deriving Repr,ToJson,FromJson

def kindOfCoop (gas : Bool) (s : Store) := if gas then s.gasProducer3001 else s.corporation12200

def asNotice (gas : Bool) (s : Store) : Notice :=
    ⟨kindOfCoop gas s,consumerMarket s.sales,s.writtenInAdvance,s.earnedAndRatable,
      if s.allocated.stamp < s.notified.stamp then s.notified else s.allocated,
      s.returnDueWithExtensions,s.certificationFiledAsPrescribed,s.refundPaidOrAccrued⟩

structure LocalDistribution where
   qualifiesUnderAllocationRule : Nat
   dutyToCertifyWhenClaiming : Bool
   stillMustCertify : Bool
   amountAfterDocumentation : Nat
   deriving Repr,ToJson,DecidableEq

/-- Separate allocation eligibility from the duty under §24406.5(b).
    Waiting for documentation need not imply a final disallowance. -/
def documentedRefund (gas : Bool) (x : Store) : Option LocalDistribution :=
    if x.allocated.valid && x.notified.valid && x.returnDueWithExtensions.valid then
      let n := asNotice gas x
      let duty := gas && x.gasProducer3001
      some ⟨Patron.localReturn false n,duty,duty && !x.certificationFiledAsPrescribed,
              Patron.localReturn gas n⟩
    else none

def refundAllowed (gas : Bool) (x : Store) :=
    kindOfCoop gas x ∧ consumerMarket x.sales ∧ x.writtenInAdvance ∧ x.earnedAndRatable ∧
    x.allocated.stamp≤x.returnDueWithExtensions.stamp ∧ x.notified.stamp≤x.returnDueWithExtensions.stamp
    deriving Decidable

def prescribedRefund (gas : Bool) (x : Store) : LocalDistribution :=
    let paid := if refundAllowed gas x then x.refundPaidOrAccrued else 0
    let duty := gas && x.gasProducer3001
    ⟨paid,duty,duty && !x.certificationFiledAsPrescribed,
      if !gas || x.certificationFiledAsPrescribed then paid else 0⟩

theorem returns_for_patrons (g : Bool) (x : Store) (r : LocalDistribution) :
   documentedRefund g x=some r ↔
    x.allocated.valid ∧ x.notified.valid ∧ x.returnDueWithExtensions.valid ∧ r=prescribedRefund g x := by
    have time : (asNotice g x).allocatedAndNotifiedOn.stamp≤x.returnDueWithExtensions.stamp ↔
       x.allocated.stamp≤x.returnDueWithExtensions.stamp ∧ x.notified.stamp≤x.returnDueWithExtensions.stamp := by
      simp [asNotice];split <;> omega
    have amt (t : Bool) : Patron.localReturn t (asNotice g x)=
       (if (¬t ∨ x.certificationFiledAsPrescribed) ∧ refundAllowed g x then x.refundPaidOrAccrued else 0) := by
       simp only [Patron.localReturn,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
       change (if _ then x.refundPaidOrAccrued else 0)=_
       simp [refundAllowed,asNotice] at time ⊢
       grind
    simp [documentedRefund,prescribedRefund,amt];grind

/-- Additional proprietary distributions do not shrink the
    patronage base. Amounts are classified under articles, bylaws
    or other contracts by year. -/
def cooperativeNet (x : Int × Nat × Nat) : Option Int :=
    if x.2.1<x.2.2 then none else some (x.1-(x.2.1-x.2.2 : Nat))

theorem exclude_additional_dividends (x : Int × Nat × Nat) (v : Int) :
    cooperativeNet x=some v ↔ x.2.2≤x.2.1 ∧ v+x.2.1=x.1+x.2.2 := by
    simp [cooperativeNet];omega

def paidOnTime (gas certified : Bool) : Store :=
   ⟨!gas,gas,.tangible,true,true,⟨2026,11,10⟩,⟨2026,11,16⟩,⟨2026,11,16⟩,certified,10000⟩
end TaxLaw.CompanyGroupLaw
