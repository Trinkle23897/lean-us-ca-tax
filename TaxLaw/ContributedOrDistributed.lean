import TaxLaw.DebtAndInvestment
namespace TaxLaw.PropertyPartnerLaw
open Lean
open California (Date)
open FirmPartner (Origin)

/-- Each link describes the *replacement*, not the prior asset. -/
inductive Replacement where
 | nonrecognitionAndSubstituted | cStock351 | noTracing
 deriving DecidableEq,Repr,ToJson,FromJson

structure Later where
 kind : Origin
 /-- Apply the partner/firm tests with §1231 holding period disregarded
     and with only §751(c)'s primary receivables. -/
 testedWithoutHoldingPeriod : Bool
 incoming : Date
 sold : Date
 saleOrExchange : Bool
 chain : List Replacement
 originalCost : Nat
 originalValue : Nat
 recognized : Int
 daysBroughtUnder1223 : Nat
 deriving Repr,ToJson,FromJson

def ends (q : Later) := ISO.afterMonths q.incoming 60
def ready (q : Later) :=
 q.testedWithoutHoldingPeriod && q.incoming.valid && q.sold.valid && q.incoming.stamp ≤ q.sold.stamp &&
 (q.kind == .receivable || q.kind == .other || (ends q).valid)

def traced (q : Later) := q.chain.all (· == .nonrecognitionAndSubstituted)
/-- §724 begins the five-year period on the contribution day.
    For §735(a)(2) Pub 541 releases inventory held *more than*
    five years. The partnership period never advances that clock. -/
def shortWindow (received : Bool) (q : Later) :=
 if received then decide (q.sold.stamp ≤ (ends q).stamp)
 else decide (q.sold.stamp < (ends q).stamp)

def income (received : Bool) (q : Later) :=
 traced q && (q.kind == .receivable ||
    (q.kind == .inventory && (!received || q.saleOrExchange) && shortWindow received q))
def capitalized (received : Bool) (q : Later) :=
 !received && traced q && q.kind == .capital && shortWindow received q

structure Character where
 ordinary : Int
 capitalLoss : Nat
 outsideThisRule : Int
 /-- Original distributed property only. Other periods require §1223. -/
 holdingDaysExceptInventoryTest : Option Nat
 deriving DecidableEq,Repr,ToJson

def later (received : Bool) (q : Later) :=
 let ord := if income received q then q.recognized else 0
 let cap := if capitalized received q then min (q.originalCost-q.originalValue) (-q.recognized).toNat else 0
 let days := if received && q.chain.isEmpty then some (q.daysBroughtUnder1223 + (civilDay q.sold-civilDay q.incoming)) else none
 if ready q then some (Character.mk ord cap (q.recognized-ord+cap) days) else none

theorem from_original_day (r : Bool) (q : Later) (v : Character) :
 later r q=some v ↔ ready q ∧
  v.ordinary = (if income r q then q.recognized else 0) ∧
  v.capitalLoss = (if capitalized r q then min (q.originalCost-q.originalValue) (-q.recognized).toNat else 0) ∧
  v.ordinary - (v.capitalLoss:Int) + v.outsideThisRule = q.recognized ∧
  v.holdingDaysExceptInventoryTest =
    (if r && q.chain.isEmpty then some (q.daysBroughtUnder1223+(civilDay q.sold-civilDay q.incoming)) else none) := by
 rcases v with ⟨a,b,c,d⟩
 by_cases h:ready q=true
 · simp only [later,h,↓reduceIte,Option.some.injEq,Character.mk.injEq,true_and]
   grind
 · simp [later,h]

theorem stops_at_stock (q : Later) (h:Replacement.cStock351 ∈ q.chain) (r : Bool) :
 income r q=false ∧ capitalized r q=false := by
 have n:traced q=false := by
   apply Bool.eq_false_iff.mpr
   intro m
   have a : ∀ c∈q.chain,c=Replacement.nonrecognitionAndSubstituted := by simpa [traced] using m
   cases a _ h
 simp [income,capitalized,n]

def anniversary (plus : Nat) : Later :=
 ⟨.inventory,true,⟨2020,6,18⟩,⟨2025,6,18+plus⟩,true,[],19000,29000,6000,720⟩
def builtIn : Later :=
 {anniversary 0 with sold:=⟨2025,6,17⟩,kind:=.capital,chain:=[.nonrecognitionAndSubstituted,.nonrecognitionAndSubstituted],
                     originalCost:=36000,recognized:= -8500}

theorem two_clocks :
 income false (anniversary 0) = false ∧ income true (anniversary 0) = true ∧
 income true (anniversary 1) = false ∧ later false builtIn = some ⟨0,7000,-1500,none⟩ := by decide +kernel
end TaxLaw.PropertyPartnerLaw
