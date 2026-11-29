import TaxLaw.CompaniesSourcingInvestments
namespace TaxLaw.ConstructionLaw
open Lean
/-- Chapter 2 nexus and income sourcing have different triggers.
    §23040.1(b)(2) restricts the latter. Dealer and trading terms
    imported from IRC §864(b)(2)(A)(ii) are established inputs. -/
inductive Operates where | itself | employee | residentBroker | commissionAgent | custodian | otherAgent
 deriving Repr,ToJson,FromJson
structure AlienTrades where
  taxableYear : Nat
  organizedCountryOrSubdivisionOutsideUS : Bool
  stocksOrSecurities864 : Bool
  onlyTradingHereForOwnAccount : Bool
  dealer864 : Bool
  otherIncomeHereSelfOrUnitaryCorporation : Bool
  through : Operates
  agentHasDiscretion : Bool
  incomeGainOrLoss : Int
  otherwiseSourceConfirmed : Bool
  deriving Repr,ToJson,FromJson
structure TraderEffect where
 excludedSource : Bool
 notDoingBusinessUnderChapter2 : Bool
 sourcedHere : Option Int
 deriving Repr,DecidableEq,ToJson
def qualifyingTrader (x : AlienTrades) :=
 x.organizedCountryOrSubdivisionOutsideUS &&
   Conform.alienTrading (.alien x.stocksOrSecurities864 x.onlyTradingHereForOwnAccount x.dealer864)
def results (x : AlienTrades) : Option TraderEffect :=
 if x.taxableYear<1999 then none else
   let isTrader := qualifyingTrader x
   let noSource := isTrader && !x.otherIncomeHereSelfOrUnitaryCorporation
   some ⟨noSource,isTrader,if noSource then some 0 else
                if x.otherwiseSourceConfirmed then some x.incomeGainOrLoss else none⟩
theorem agency_irrelevant (x : AlienTrades) (a : Operates) (d : Bool) :
  results {x with through:=a,agentHasDiscretion:=d} = results x := rfl
theorem two_consequences (x : AlienTrades) (v : TraderEffect) :
 results x=some v ↔ x.taxableYear≥1999 ∧
   (v.notDoingBusinessUnderChapter2=true ↔ x.organizedCountryOrSubdivisionOutsideUS ∧
      x.stocksOrSecurities864 ∧ x.onlyTradingHereForOwnAccount ∧ ¬x.dealer864) ∧
   (v.excludedSource=true ↔ v.notDoingBusinessUnderChapter2 ∧ ¬x.otherIncomeHereSelfOrUnitaryCorporation) ∧
   (v.excludedSource → v.sourcedHere=some 0) ∧
   (¬v.excludedSource → v.sourcedHere=(if x.otherwiseSourceConfirmed then some x.incomeGainOrLoss else none)) := by
   have k : qualifyingTrader x = true ↔ x.organizedCountryOrSubdivisionOutsideUS ∧
      x.stocksOrSecurities864 ∧ x.onlyTradingHereForOwnAccount ∧ ¬x.dealer864 := by
      simp [qualifyingTrader,Conform.alienTrading,and_assoc]
   rw [←k]; cases v; cases q:qualifyingTrader x <;> simp [results,q] <;>grind
end TaxLaw.ConstructionLaw
