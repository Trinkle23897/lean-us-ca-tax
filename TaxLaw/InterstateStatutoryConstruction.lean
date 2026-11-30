import TaxLaw.NetworkSalesAndPartnerships
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Substitute)
deriving instance Repr,ToJson,FromJson,DecidableEq for Substitute

structure EquitableRequest where
  ordinaryFormulaFailsToFairlyRepresent : Bool
  reasonable : Bool
  substitute : Substitute
  proposedAdditionalFactorsFair : Bool
  otherMethodEquitable : Bool
  wholeOrSelectedPart : Option String
  deriving Repr,ToJson,FromJson

def supportedMethod (p : EquitableRequest) :=
  match p.substitute with
  | .separateAccounts | .removeFactors => true
  | .additionalFactors => p.proposedAdditionalFactorsFair
  | .otherEquitable => p.otherMethodEquitable

/-- A petition and the Board's power to require the same method
    arise together. A filed petition alone is not an adoption. -/
def proposedMethod (x : EquitableRequest) : Option (Substitute × Option String) :=
  if x.ordinaryFormulaFailsToFairlyRepresent && x.reasonable && supportedMethod x
  then some (x.substitute,x.wholeOrSelectedPart) else none

def reasonableSubstitute (x : EquitableRequest) :=
  x.ordinaryFormulaFailsToFairlyRepresent ∧ x.reasonable ∧
   (x.substitute=.additionalFactors → x.proposedAdditionalFactorsFair) ∧
   (x.substitute=.otherEquitable → x.otherMethodEquitable)
  deriving Decidable

theorem petition_or_require (x : EquitableRequest) (v : Option (Substitute × Option String)) :
   some (proposedMethod x)=some v ↔
    (reasonableSubstitute x ∧ v=some (x.substitute,x.wholeOrSelectedPart)) ∨
    (¬reasonableSubstitute x ∧ v=none) := by
  cases m : x.substitute <;> simp [proposedMethod,supportedMethod,reasonableSubstitute,m] <;> grind

inductive Compact where
  | uniformity | name | dividendBooks
  deriving DecidableEq

structure Context where
  provisionTimes100 : Nat
  dividendRevenueCADomiciled : Nat
  pendingDividendLitigation : Bool
  deriving Repr,ToJson,FromJson

inductive Construction where
  | outsideRange
  | uniformInterpretation (reenactedWithoutInferredChange : Bool)
  | mayCiteUniformDivisionOfIncomeForTaxPurposesAct
  | reflectDividendRevenueSeparately (amount : Nat) (avoidInferenceInLitigation : Bool)
  deriving Repr,DecidableEq,ToJson

def interpretCompact (k : Compact) (p : Context) : Construction :=
  let inAct := p.provisionTimes100≥2512000 && p.provisionTimes100≤2513900
  match k with
  | .uniformity => if inAct then .uniformInterpretation (p.provisionTimes100≤2513700) else .outsideRange
  | .name => if inAct then .mayCiteUniformDivisionOfIncomeForTaxPurposesAct else .outsideRange
  | .dividendBooks => .reflectDividendRevenueSeparately p.dividendRevenueCADomiciled p.pendingDividendLitigation

def CompactEffect (k : Compact) (p : Context) (v : Construction) : Prop :=
   let covered := 2512000≤p.provisionTimes100 ∧ p.provisionTimes100≤2513900
   match k with
   | .uniformity => (¬covered ∧ v=.outsideRange) ∨
       (covered ∧ v=.uniformInterpretation (decide (p.provisionTimes100≤2513700)))
   | .name => (¬covered ∧ v=.outsideRange) ∨
       (covered ∧ v=.mayCiteUniformDivisionOfIncomeForTaxPurposesAct)
   | .dividendBooks => v=.reflectDividendRevenueSeparately p.dividendRevenueCADomiciled p.pendingDividendLitigation

theorem scope_of_uniform_act (k : Compact) (p : Context) (v : Construction) :
   some (interpretCompact k p)=some v ↔ CompactEffect k p v := by
   cases k <;> simp [interpretCompact,CompactEffect] <;> grind
end TaxLaw.CompanyGroupLaw
