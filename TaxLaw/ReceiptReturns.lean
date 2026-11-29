import TaxLaw.ProtectedClaims
namespace TaxLaw.ProtectedLaw
open Lean
def clergyCodes : List Code := [.room,.stateRoom,.ministrations]
def ServiceClaims (x : ChurchEmployee) (v : ClergyReturn) : Prop :=
 MinistryReturn x v ∧
 Gives .room (.allowance x.home) (.allowance v.federalExclusion) ∧
 Gives .stateRoom (.allowance x.home) (.allowance v.californiaExclusion) ∧
 (active4361 x ↔ ∃ y m, y≤2025 ∧ x.approved?=some m ∧
                                      Gives .ministrations (.application m) (.application y))
theorem church_return (x : ChurchEmployee) (v : ClergyReturn) (t : clergy x=.ok v) :
 ServiceClaims x v := by
 have h:=rent_and_payroll x v t
 simp only [ServiceClaims,entered]
 refine ⟨h,liftRule _ h.1,liftRule _ h.2.1,?_⟩
 change active4361 x ↔ ∃ y m, y≤2025 ∧ x.approved?=some m ∧
                           (SE.irrevocableFrom m).map Reply.application=some (.application y)
 cases p : x.approved? with
 | none => simp [active4361,p]
 | some m =>
   simp [active4361,p]
   cases e : SE.irrevocableFrom m <;> simp

def contractCodes : List Code := [.deferredPay,.soldier]
def PensionClaims (x : Sailor) (v : Retiree) : Prop :=
 TwoPensions x v ∧
 Gives .deferredPay (.retainer x.detail) (.retainer (v.chapter73AndRecovered,v.cost)) ∧
 Gives .soldier (.cap (retirementProposition x v)) (.cap (v.taxes.stateExclusion,20301201))
theorem pension_return (x : Sailor) (v : Retiree) (t : retiredWithCost x=.ok v) :
 PensionClaims x v := by
 have h:=cost_before_ceiling x v t
 simp only [PensionClaims,entered]
 exact ⟨h,liftRule _ h.1,liftRule _ h.2.1⟩

def fundCodes : List Code := [.fund,.portfolio]
def DividendClaims (x : Portfolio) (v : PortfolioTax) : Prop :=
 BothDividends x v ∧ Gives .fund (.dividend x.us) (.dividend v.federal) ∧
 Gives .portfolio (.dividend x.ca) (.dividend v.state)
theorem fund_return (x : Portfolio) (v : PortfolioTax) (t : portfolio2025 x=.ok v) :
 DividendClaims x v := by
 have h:=reported_in_each x v t
 simp only [DividendClaims,entered]
 exact ⟨h,liftRule _ h.1,liftRule _ h.2.1⟩
end TaxLaw.ProtectedLaw
