import TaxLaw.FinancingRules
namespace TaxLaw.FinancingLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl
def realCodes := [Code.credits,.mortgage,.activity,.facilities,.filing,.prefs,.stateAlt,
                  .tenants,.corporateThen,.corporateNext]
def oldCodes := [Code.ownerEarlier,.corporateEarlier,.insurerEarlier]
def issuedCodes := [ProtectedLaw.Code.municipal,.issuer,.override]
def saleCodes := [RealLaw.Code.home,.stateHome]
def SaleClaims (x : Selling) (v : Issue.Consequence) :=
 ProtectedLaw.Gives .municipal (.issued (x.issuer,x.interest)) (.issued x.interest.interest) ∧
 RealLaw.Gives .home (.exclusion (listing x)) (.exclusion (RealLaw.counts v.sale.federal)) ∧
 RealLaw.Gives .stateHome (.exclusion (listing x)) (.exclusion (RealLaw.counts v.sale.california)) ∧
 Gives .mortgage (.modified (beforeGain x v)) (.modified (v.recaptureMAGI,v.percentIncome)) ∧
 Gives .mortgage (.charge (actualEvent x v)) (.charge v.recapture8828) ∧ Receipt143 x v
theorem soldHome (x : Selling) (v : Issue.Consequence) (h : withInterest x=.ok v) :
 SaleClaims x v := by
 have t:=debt_and_disposition x v h
 obtain ⟨a,b,c,d,e,_⟩:=debt_and_disposition x v h
 refine ⟨?_,?_,?_,?_,?_,t⟩
 · rw [ProtectedLaw.entered];exact ProtectedLaw.liftRule _ a
 · rw [RealLaw.entered];exact RealLaw.liftRule _ b
 · rw [RealLaw.entered];exact RealLaw.liftRule _ c
 · rw [entered];exact liftRule _ (congrArg some d)
 · rw [entered];exact liftRule _ e

def CertificateClaims (x : ConditionalPurchase) (v : Applied25) :=
 Receipt25 x v ∧ Gives .mortgage (.receipt x.facts) (.receipt v.conditions) ∧
 ∃ b, Personal.calculate (returnBefore25 x v.conditions)=.ok b ∧
 let c:=applyCertificate x v.conditions b.federal.line.incomeTaxAfterCredits.toNat
 Gives .credits (.carry (c,x.interestDuringCoveredPeriod,x.interestDuringCoveredPeriod))
    (.carry (v.credit,v.deductibleBeforeItemizationUS,v.deductibleBeforeItemizationCA))
theorem certifiedHome (x : ConditionalPurchase) (v : Applied25) (h : buyHome x=.ok v) :
 CertificateClaims x v := by
 have t:=award_before_deductions x v h
 obtain ⟨_,q,b,r,u,d,_⟩:=award_before_deductions x v h
 refine ⟨t,?_,b,r,?_⟩
 · rw [entered];exact liftRule _ q
 let c:=applyCertificate x v.conditions b.federal.line.incomeTaxAfterCredits.toNat
 have e:=(spend_before_carry c v.credit).mpr u
 have f:some (apply25 (c,x.interestDuringCoveredPeriod,x.interestDuringCoveredPeriod))=
   some (v.credit,v.deductibleBeforeItemizationUS,v.deductibleBeforeItemizationCA):=by
   simp only [apply25,Option.some.inj e];rw [d]
 exact (entered _ _ _).mpr (liftRule _ f)
end TaxLaw.FinancingLaw
