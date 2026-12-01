import TaxLaw.CheckCorporateTradingLevy
import TaxLaw.CheckCorporateSeparateDuties

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Traded

inductive PublicQuestion where
  | classify (year : Partnership)
  | determineRent (partner : ConstructionLaw.Rent)
  deriving Repr, ToJson, FromJson

def dateGap := "核实 2025 年起始的纳税期、交易日及既有合伙的设立和变更日"
def grossGap := "需提供在选定期间内的经营毛所得与州申报期限，或逐期完整的毛所得分类。零分母须另核"
def rentGap := "合伙权益按价值计须有有效分母及不超过全部权益的份额"

def rentQuestion := established rentGap ConstructionLaw.at_least_five ⟨5,100,true,false⟩
def rentResult (p : Bool × Bool) := Treatment.rentalItem p.1 p.2

def treatment (state : Bool) : PublicQuestion → Outcome Treatment
  | .classify p => if isPublic p then requireFacts (adequate p) dateGap
      (finding grossGap (taxStatus state p)) else .outside
  | .determineRent r => identified rentResult (rentQuestion.run r)

def TradedLiability (state : Bool) (caseFacts : PublicQuestion) (y : Outcome Treatment) :=
  match caseFacts with
  | .classify p => (¬p.onEstablishedMarket ∧ ¬p.readilyTradableOnSecondaryMarketOrEquivalent ∧ y = Outcome.outside) ∨
    ((p.onEstablishedMarket ∨ p.readilyTradableOnSecondaryMarketOrEquivalent) ∧
      Supported (adequate p) dateGap (Finding grossGap (PublicTax state p) y) y)
  | .determineRent r => Assigned rentResult (rentQuestion.law r) y

theorem status_and_tax (state : Bool) (facts : PublicQuestion) (y : Outcome Treatment) :
    treatment state facts = y ↔ TradedLiability state facts y := by
  cases facts with
  | determineRent q => exact assigned (rentQuestion.agrees q) rentResult y
  | classify p =>
    have regular : requireFacts (adequate p) dateGap (finding grossGap (taxStatus state p)) = y ↔
        Supported (adequate p) dateGap (Finding grossGap (PublicTax state p) y) y :=
      supported Iff.rfl (found (unique_liability state p) y)
    simp [treatment,TradedLiability,isPublic,←regular]
    grind

def partnership : Partnership :=
  ⟨calendar,⟨2025,8,8⟩,false,true,earlyStock,false,false,false,false,none,
    some ⟨(1000100,508900),[(101101,60201)],some ⟨2026,3,16⟩⟩⟩

def ptp (state : Bool) := rule (TradedLiability state) (treatment state) (status_and_tax state)
  (.classify partnership)

theorem credits_exclude_entity_tax :
    treatment false (.classify partnership) =
      .ordinary (.electing1987 ⟨.usChapter1Estimate6655As11OnGross,1101201,38542035,false⟩) ∧
    treatment true (.classify partnership) =
      .ordinary (.electing1987 ⟨.californiaPart11LikeCorporationInterestAndPenalties19147OnGross
         ⟨2026,3,16⟩,569101,5691010,false⟩) := by decide +kernel

theorem day_of_new_business :
    let x := { partnership with election := {earlyStock with newLine := some partnership.asOf},
                                income := some (incomeExample 101) }
    treatment true (.classify x) = .ordinary (.corporation true) ∧
    treatment true (.classify {x with income := some (incomeExample 100)}) =
         .ordinary .qualifyingIncomeException ∧
    treatment true (.classify {x with income := none}) = .needs grossGap := by decide +kernel

end Traded
end TaxLaw.CheckCorporate
