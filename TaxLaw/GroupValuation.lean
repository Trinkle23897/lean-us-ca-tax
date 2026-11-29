import TaxLaw.IssuerCaps
namespace TaxLaw.Norms
open Lean
open QSBS
def researchMeasure : Norms.Rule :=
  ⟨.plain,"",.plain,"Any determination under this paragraph",.shallLaw,"be made without regard to whether a corporation has any gross income from such activities at the time of the determination"⟩
def portfolioRule : Norms.Rule :=
  ⟨.plain,"",.plain,"A corporation",.shallLaw,"be treated as failing to meet the requirements of paragraph (1) for any period during which more than 10 percent of the value of its assets (in excess of liabilities) consists of stock or securities in other corporations which are not subsidiaries of such corporation (other than assets described in paragraph (6))"⟩
def realtyRule : Norms.Rule :=
  ⟨.plain,"",.plain,"A corporation",.shallNotLaw,"be treated as meeting the requirements of paragraph (1) for any period during which more than 10 percent of the total value of its assets consists of real property which is not used in the active conduct of a qualified trade or business"⟩
def relatedOwner : Norms.Rule :=
  ⟨.purposes,"the preceding sentence",.plain,"any reference to the taxpayer",.shallLaw,"be treated as including a reference to any person who is related (within the meaning of section 267(b) or 707(b)) to the taxpayer"⟩
def transferCeiling : Norms.Rule :=
  ⟨.ifTail,"the stock which is treated as qualified small business stock by reason of subparagraph (A) is issued by a corporation which (as of the time of the transfer described in subparagraph (A)) is a qualified small business",.plain,"The preceding sentence",.shallNotLaw,"apply"⟩
def stockGuidance : Norms.Rule :=
  ⟨.plain,"",.plain,"The Secretary",.shall,"prescribe such regulations as may be appropriate to carry out the purposes of this section, including regulations to prevent the avoidance of the purposes of this section through split-ups, shell corporations, partnerships, or otherwise"⟩

def assetsPassed (x : Stock) :=
  x.groupMaximumBefore ≤ assetsLimit x.issued && x.groupImmediatelyAfter ≤ assetsLimit x.issued &&
    x.reportingAgreement
def consideration (x : Acquisition) := x == .money || x == .nonStockProperty || x == .services
theorem issuer_tests (x : Stock) :
    Lists.read (.logic .allOf) [57,58,59] (OrdinaryBase.evidenceFor
      [(57,x.groupMaximumBefore ≤ assetsLimit x.issued),(58,x.groupImmediatelyAfter ≤ assetsLimit x.issued),
       (59,x.reportingAgreement)]) = .resolved (.test (.condition (assetsPassed x))) ∧
    (issueTest x → assetsPassed x) := by
  constructor
  · evaluate_group; simp [assetsPassed,Bool.and_assoc]
  · simp [issueTest,assetsPassed];grind

theorem original_issue (x : Stock)
    (eligibleIssuerType : x.atIssue = .domesticC) (enacted : x.issued.stamp > 19930810) :
    Lists.read (.logic .allOf) [45,46] (OrdinaryBase.evidenceFor
      [(45,assetsPassed x),(46,consideration x.acquisition)]) =
      .resolved (.test (.condition (issueTest x))) ∧
    consideration .underwriting = false := by
  constructor
  · evaluate_group
    simp [assetsPassed,issueTest,eligibleIssuerType,enacted,consideration];grind
  · rfl

-- For a §1563(a)(1) chain, supplied after exclusions and
-- constructive ownership; §1563(a)(4) is set aside. For
-- the active-business look-through, keep the parent share
-- distinct from the aggregate controlled-group gross basis.
structure BusinessValue where
  cash : Nat
  otherBasesIncludingFMVRestatements : List Nat
def groupValue (members : List BusinessValue) :=
  (members.map fun m => m.cash+m.otherBasesIncludingFMVRestatements.sum).sum
def lookedThrough (vote value ratable equityAndDebt underlying : Nat) :=
  if Assets.control vote value then ratable*underlying else 1000000*equityAndDebt
theorem control_boundary (v w r e a : Nat) :
    lookedThrough v w r e a = (if 500000 < v ∨ 500000 < w then r*a else 1000000*e) ∧
    lookedThrough 500000 500000 r e a = 1000000*e ∧
    ∀ m ms, groupValue (m::ms) = m.cash+m.otherBasesIncludingFMVRestatements.sum+groupValue ms := by
  simp [lookedThrough,Assets.control,groupValue]

def reserveUse (working investment expectedQualifiedWithin2Years : Bool) :=
  working || (investment && expectedQualifiedWithin2Years)
theorem working_allocation (w i e : Bool) (p : AssetPeriod) :
    Lists.read (.logic .anyOf) [88,89] (OrdinaryBase.evidenceFor [(88,w),(89,i && e)]) =
      .resolved (.test (.condition (reserveUse w i e))) ∧
    (p.atLeastTwoYearsOld → working p ≤ p.total) := by
  refine ⟨?_,reserves_cap p⟩
  evaluate_group; rfl

def preliminary (futureQualified startup195 domestic174a foreign174 house41 : Bool) (_gross : Nat) :=
  futureQualified && (startup195 || domestic174a || foreign174 || house41)
theorem beginning_without_receipts (q a d f h : Bool) (gross : Nat) :
    Quoted.interpret (.directive researchMeasure) (some true) (conveyed none none) = yesEntry .affirm true ∧
    preliminary q a d f h 0 = preliminary q a d f h gross ∧
    (preliminary q a d f h gross ↔ q ∧ (a ∨ d ∨ f ∨ h)) := by
  refine ⟨legal_finding researchMeasure (by check_words) rfl rfl _ rfl,rfl,?_⟩
  simp [preliminary,or_assoc]

theorem portfolio_failure (p : AssetPeriod)
    (bad : p.total - p.liabilities < 10*p.portfolioNonSubsidiaries) :
    Quoted.interpret (.directive portfolioRule) (some true) (conveyed none none) = yesEntry .affirm true ∧
    (active p ↔ p.type = .domesticC ∧ p.specializedSBIC) := by
  refine ⟨legal_finding portfolioRule (by check_words) rfl rfl _ rfl,?_⟩
  simp [active,show ¬10*p.portfolioNonSubsidiaries ≤ p.total-p.liabilities by omega]
theorem realty_failure (p : AssetPeriod) (bad : p.total < 10*p.inactiveRealEstate) :
    Quoted.interpret (.directive realtyRule) (some true) (conveyed none none) = yesEntry .deny true ∧
    (active p ↔ p.type = .domesticC ∧ p.specializedSBIC) := by
  refine ⟨legal_finding realtyRule (by check_words) rfl rfl _ rfl,?_⟩
  simp [active,show ¬10*p.inactiveRealEstate ≤ p.total by omega]
end TaxLaw.Norms
