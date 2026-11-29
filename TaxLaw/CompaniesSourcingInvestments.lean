import TaxLaw.LendersAndOrdinaryItems
namespace TaxLaw.ConstructionLaw
open Lean
open Situs (Asset Ratios)
inductive Commerce where | intrastate | interstate | foreign
 deriving Repr,ToJson,FromJson
structure Sources where
  tangibleHere : Bool
  intangibleLocatedOrSitusHere : Bool
  activitiesHere : Bool
  commerce : Commerce
  deriving Repr,ToJson,FromJson
def beforeExclusions (x : Sources) :=
 provenIf (x.tangibleHere || x.intangibleLocatedOrSitusHere || x.activitiesHere)
theorem all_commerce (x : Sources) (v : Bool) :
 beforeExclusions x=some v ↔
    (x.tangibleHere ∨ x.intangibleLocatedOrSitusHere ∨ x.activitiesHere) ∧ v=true ∧
    ∀ c, beforeExclusions {x with commerce:=c}=beforeExclusions x := by
  simp [beforeExclusions,positive_only,or_assoc]
def wellFormed : Asset → Bool
 | .partnershipInterest r => Situs.consistent r
 | _ => true

def screened (x : Asset) := if wellFormed x then some (Situs.qualifying x) else none
theorem investment_securities (x : Asset) (v : Bool) :
 screened x=some v ↔ wellFormed x ∧
   (v=true ↔ (∃ i, x=.listed i ∨ x=.optionOn i) ∨ x=.regulatedFuture ∨ x=.other true ∨
    (∃ r, x=.partnershipInterest r ∧
      90*r.allAssetCost≤100*Situs.eligibleCost r ∧
      90*r.grossIncome≤100*r.interestDividendsAndQualifyingGains)) := by
  cases x <;> simp [screened,wellFormed,Situs.qualifying,←Situs.two_tests] <;>grind

/-- §23040.1(a)(1),(b)(1) and (d). Interests in a second
    partnership have to pass that partnership's two tests. -/
structure Invested where
  yearBegins : Nat
  generalSourceEstablished : Bool
  distributing : Ratios
  security : Asset
  distributiveInterestDividendsOrSaleOrExchangeGain : Bool
  thisCompanyManagesOrHasOtherIncomeHere : Bool
  unitaryCompanyOrPartnershipManagesOrHasOtherIncomeHere : Bool
  usualOfficeHere : Bool
  amount : Nat
  deriving Repr,ToJson,FromJson
def asCorporate (p : Invested) : Conform.CompanySource :=
 ⟨p.generalSourceEstablished,false,p.thisCompanyManagesOrHasOtherIncomeHere,
   .partner p.distributing p.security p.distributiveInterestDividendsOrSaleOrExchangeGain
     p.unitaryCompanyOrPartnershipManagesOrHasOtherIncomeHere⟩
def excludeGain (p : Invested) : Option (Bool × Nat) :=
 if p.yearBegins<1999 || !Situs.consistent p.distributing || !wellFormed p.security then none
 else if Conform.investmentHere (asCorporate p) then some (true,0)
 else if p.generalSourceEstablished then some (false,p.amount) else none
def NoSource (p : Invested) :=
 p.distributiveInterestDividendsOrSaleOrExchangeGain ∧
  90*p.distributing.allAssetCost≤100*Situs.eligibleCost p.distributing ∧
  90*p.distributing.grossIncome≤100*p.distributing.interestDividendsAndQualifyingGains ∧
  Situs.qualifying p.security ∧ ¬p.thisCompanyManagesOrHasOtherIncomeHere ∧
  ¬p.unitaryCompanyOrPartnershipManagesOrHasOtherIncomeHere
theorem capital_and_income (p : Invested) (v : Bool × Nat) :
 excludeGain p=some v ↔ 1999≤p.yearBegins ∧ Situs.consistent p.distributing ∧
  wellFormed p.security ∧
    ((NoSource p ∧ v=(true,0)) ∨ (¬NoSource p ∧ p.generalSourceEstablished ∧ v=(false,p.amount))) := by
  have k : Conform.investmentHere (asCorporate p) = true ↔
     Situs.consistent p.distributing ∧ NoSource p := by
    simp [Conform.investmentHere,asCorporate,NoSource,Situs.two_tests];grind
  simp [excludeGain,k];grind
theorem office_not_dispositive (p : Invested) :
 excludeGain {p with usualOfficeHere:=true}=excludeGain {p with usualOfficeHere:=false} := rfl
def ninOne (i : Nat) : Invested :=
 ⟨2025,true,⟨1600000,192000,8000,2000000,i,100000⟩,.listed .bondOrDebt,true,false,false,true,65000⟩
end TaxLaw.ConstructionLaw
