import TaxLaw.InterestAtBothLevels
namespace TaxLaw.BondLaw
open Lean
open EnterpriseLaw (reported)
-- Monetary intermediates are exact rationals. The books provide
-- NAIC amounts, risk/reserve components and any regulatory relief.
abbrev QMoney := Int × Nat
inductive CoverageLine where
 | ordinary | life
 | guaranty (sufficientNumerator sufficientDenominator : Nat)
 | otherPrescribed (numerator denominator : Nat)
 deriving Repr,FromJson,ToJson
def multiplier : CoverageLine → Option Rat
 | .ordinary=>some 1
 | .life=>some (13/10)
 | .guaranty a b=>if b=0 then none else some (min (23/10) ((a:Rat)/b))
 | .otherPrescribed a b=>if b=0 then none else some ((a:Rat)/b)
structure Reinsurance where
 classified : CoverageLine
 directWritten : Nat
 assumed : Nat
 ceded : Nat
 deriving Repr,FromJson,ToJson
def countedPremium (x : Reinsurance) := (multiplier x.classified).map fun r=>
 reported (r*(x.directWritten+x.assumed-(x.ceded:Rat)))
theorem premium_weight (x : Reinsurance) (v : QMoney) :
 countedPremium x=some v ↔
 ∃ r,multiplier x.classified=some r ∧ v=reported (r*(x.directWritten+x.assumed-(x.ceded:Rat))) := by
 cases e:multiplier x.classified <;>simp [countedPremium,e];grind
structure Investments where
 statementIncludingRealizations : Int
 groupLossExceptReinsurance : Nat
 groupDividends : Nat
 eliminatedGroupDividendsAlready : Nat
 includedInCombinedReportOtherwise : Int
 authorizedDeviationPreventingManipulationOrDistortion : Int
 deriving Repr,FromJson,ToJson
def investments (x : Investments) : Option Int :=
 if x.eliminatedGroupDividendsAlready>x.groupDividends then none else
 some (x.statementIncludingRealizations + x.groupLossExceptReinsurance -
     (x.groupDividends-x.eliminatedGroupDividendsAlready) -
     x.includedInCombinedReportOtherwise + x.authorizedDeviationPreventingManipulationOrDistortion)
theorem exclusions_once (x : Investments) (v : Int) :
 investments x=some v ↔ x.eliminatedGroupDividendsAlready≤x.groupDividends ∧
 v+x.groupDividends+x.includedInCombinedReportOtherwise=x.statementIncludingRealizations+
 x.groupLossExceptReinsurance+x.eliminatedGroupDividendsAlready+x.authorizedDeviationPreventingManipulationOrDistortion := by
 simp [investments];grind
def manual (year : Nat) := max year 2004 * 10000+101
theorem risk_vintage (year v : Nat) :
 some (manual year)=some v ↔ (if year<2004 then v=20040101 else v=year*10000+101) := by
 simp [manual];grind
-- P&C uses underwriting losses and expense risk after discount.
-- Life uses life/accident/health reserves, deposits and claims.
inductive InsuranceRisk where
 | casualty (underwriting : Nat)
 | life (lifeAccidentHealth deposits contractClaims : Nat)
 deriving Repr,FromJson,ToJson
def exposure : InsuranceRisk → Nat
 | .casualty n=>n
 | .life a b c=>a+b+c
def similarRisk (x y : InsuranceRisk) := match x,y with
 | .life ..,.life .. | .casualty ..,.casualty ..=>true
 | _,_=>false
structure Members where
 totalWeightedPremium : Nat
 ownGroupPremium : Nat
 includesAffiliateAssumptionsOriginatingOutside : Nat
 groupRisk : InsuranceRisk
 totalRisk : InsuranceRisk
 deriving Repr,FromJson,ToJson
def memberData (x : Members) :=
 x.totalWeightedPremium>0 && x.ownGroupPremium≤x.totalWeightedPremium &&
 x.includesAffiliateAssumptionsOriginatingOutside≤x.ownGroupPremium &&
 similarRisk x.groupRisk x.totalRisk && exposure x.totalRisk>0 && exposure x.groupRisk≤exposure x.totalRisk
def premiumPart (x : Members) := ((x.ownGroupPremium-x.includesAffiliateAssumptionsOriginatingOutside:Nat):Rat)/x.totalWeightedPremium
def riskPart (x : Members) := (exposure x.groupRisk:Rat)/exposure x.totalRisk
def relatedPart (x : Members) := max (premiumPart x) (riskPart x)
def memberPart (x : Members) := if memberData x then some (reported (relatedPart x)) else none
theorem compare_both (x : Members) (v : QMoney) :
 memberPart x=some v ↔ memberData x ∧
 ((premiumPart x≤riskPart x ∧ v=reported (riskPart x)) ∨
  (riskPart x≤premiumPart x ∧ v=reported (premiumPart x))) := by
 simp [memberPart,relatedPart];grind
def casualtyGroup : Members := ⟨900000,150000,60000,.casualty 200,.casualty 1000⟩
end TaxLaw.BondLaw
