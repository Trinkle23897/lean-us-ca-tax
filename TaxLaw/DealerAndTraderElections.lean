import TaxLaw.EffectiveChangesOfMethod
import TaxLaw.MarketBooks
namespace TaxLaw.AnnualTaxLaw
open Lean
open Accounts
def MarketScope (h : Holding) : Prop :=
  h.eligibleSecurityOrCommodity ∧
   (h.participant = .dealerSecurity ∨ (h.participant ≠ .investor ∧ h.validFederalElectionInTrade)) ∧
   (¬h.identifiedTimely ∨ ¬h.dealerExceptionOrUnconnectedTrade ∨ h.valueWhenExceptionEnded.isSome)

theorem elected_and_identified (ca : Bool) (h : Holding) :
    (market ca h).marked ↔ MarketScope h := by
  simp [MarketScope,market,useMarket,identified];grind

def markAsset (ca : Bool) (h : Holding) : Option Mark :=
  if (marketBoth h).toOption.isSome then some (market ca h) else none

theorem post_identification_only (ca : Bool) (h : Holding) (v : Mark) :
    markAsset ca h=some v ↔ (marketBoth h).toOption.isSome ∧
    (v.marked=true ↔ MarketScope h) ∧
    (v.inventory=true ↔ v.marked ∧ h.stockInTrade) ∧
    let cost := if ca then h.costCA else h.costUS
    let comparison := if h.identifiedTimely && h.dealerExceptionOrUnconnectedTrade
           then h.valueWhenExceptionEnded.getD cost else cost
    (v.marked → v.current=(h.marketAtClose:Int)-comparison) ∧ (¬v.marked → v.current=0) ∧
    v.newBook=(cost:Int)+v.current := by
  rcases v with ⟨a,b,d,c⟩
  simp only [markAsset,←elected_and_identified ca h,market,identified]
  grind

inductive MarketChange where
  | securities1993 | election1997 | requiredBy7003
  deriving Repr,ToJson,FromJson,DecidableEq

structure StateMark where
  cause : MarketChange
  federalElectionYearBegan : Option Nat
  firstTaxableYearAtOrAfterCutoff : Nat
  yearNumberFromFirst : Nat
  identificationTimelyUnderFederalRule : Bool
  adjustment : Int
  deriving Repr,ToJson,FromJson

structure Transition where
  bindingStateElectionStarts : Option Nat
  share : Option (Int × Nat)
  changeDeemedInitiatedWithConsent : Bool
  federalTimelinessSuffices : Bool
  deriving Repr,ToJson,DecidableEq

def transitionDates : MarketChange → Nat × Nat
  | .securities1993 => (19970101,5)
  | .election1997 => (19980101,4)
  | .requiredBy7003 => (20020101,3)

def transitionCA (q : StateMark) : Option Transition :=
  let (start,years) := transitionDates q.cause
  let election := q.cause == .election1997
  if q.firstTaxableYearAtOrAfterCutoff<start || (election && q.federalElectionYearBegan.isNone) then none
  else some {
    bindingStateElectionStarts := if election then q.federalElectionYearBegan.map
        (fun s => if s < 19980101 then q.firstTaxableYearAtOrAfterCutoff else s) else none
    share := if q.yearNumberFromFirst<years then some (q.adjustment,years) else none
    changeDeemedInitiatedWithConsent := q.cause == .requiredBy7003 && q.yearNumberFromFirst==0
    federalTimelinessSuffices := election && q.identificationTimelyUnderFederalRule }

theorem historical_spread (q : StateMark) (v : Transition) :
    transitionCA q=some v ↔
     let d := transitionDates q.cause
     d.1≤q.firstTaxableYearAtOrAfterCutoff ∧
     (q.cause=.election1997 → ∃ s, q.federalElectionYearBegan=some s ∧
       v.bindingStateElectionStarts=some (if s<19980101 then q.firstTaxableYearAtOrAfterCutoff else s)) ∧
     (q.cause≠.election1997 → v.bindingStateElectionStarts=none) ∧
     (v.federalTimelinessSuffices=true ↔ q.cause=.election1997 ∧ q.identificationTimelyUnderFederalRule) ∧
     (v.changeDeemedInitiatedWithConsent=true ↔ q.cause=.requiredBy7003 ∧ q.yearNumberFromFirst=0) ∧
     (q.yearNumberFromFirst<d.2 → v.share=some (q.adjustment,d.2)) ∧
     (d.2≤q.yearNumberFromFirst → v.share=none) := by
  rcases v with ⟨e,s,f,i⟩
  cases c : q.cause <;> cases a : q.federalElectionYearBegan <;>
    simp [transitionCA,transitionDates,c,a] <;> grind
end TaxLaw.AnnualTaxLaw
