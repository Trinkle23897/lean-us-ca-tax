import TaxLaw.PipedUtilitiesAndPropane
import TaxLaw.SalesRates
namespace TaxLaw.SaleExemptionsLaw
open Lean
/-! 2025 under Reg. 1599. Market value controls the single-transaction
threshold. Consideration attributable to eligible items controls the
dollar exclusion. -/
inductive Metal where
 | presentOrFormerLegalMetalMoney | americanArtsGoldMedallion
 | nonMonetizedGold | nonMonetizedSilver | numismaticCoin
 | other
 deriving Repr, DecidableEq, ToJson, FromJson

structure BullionLot where
 kind : Metal
 marketCents : Nat
 considerationCents : Nat
 deriving Repr, ToJson, FromJson

structure Exchange where
 lotsInOneTransaction : List BullionLot
 sellerOrIntermediaryRegisteredOrRegistrationNotRequired : Bool
 deriving Repr, ToJson, FromJson

def eligibleLots (x : Exchange) := x.lotsInOneTransaction.filter (fun a => a.kind != .other)
def worth (xs : List BullionLot) := (xs.map BullionLot.marketCents).sum
def priceOf (xs : List BullionLot) := (xs.map BullionLot.considerationCents).sum

def qualifiesInBulk (x : Exchange) :=
 let eligible := eligibleLots x
 Products.sector (.bullion true x.sellerOrIntermediaryRegisteredOrRegistrationNotRequired (worth eligible))

structure MetalBase where
 gross : Nat
 eligibleValue : Nat
 excluded : Nat
 net : Nat
 deriving Repr, ToJson, DecidableEq

def metalBase (x : Exchange) : MetalBase :=
 let gross := priceOf x.lotsInOneTransaction
 let ex := if (qualifiesInBulk x).effect == .exemptBoth then priceOf (eligibleLots x) else 0
 ⟨gross,worth (eligibleLots x),ex,gross-ex⟩

theorem eligible_price_cap (x : Exchange) : priceOf (eligibleLots x) ≤ priceOf x.lotsInOneTransaction := by
 unfold eligibleLots priceOf
 induction x.lotsInOneTransaction with
 | nil => simp
 | cons a rest ih => by_cases h : a.kind = .other <;> simp [h] <;> omega

theorem metals_and_ordinary_goods (x : Exchange) (v : MetalBase) :
 some (metalBase x)=some v ↔
    v.gross=priceOf x.lotsInOneTransaction ∧ v.eligibleValue=worth (eligibleLots x) ∧
    v.excluded=(if x.sellerOrIntermediaryRegisteredOrRegistrationNotRequired ∧ v.eligibleValue≥200000
                  then priceOf (eligibleLots x) else 0) ∧
    v.net+v.excluded=v.gross := by
 have cap := eligible_price_cap x
 cases v
 simp [metalBase,qualifiesInBulk,Products.sector,Products.on];grind

def receiptsOfExchange (x : Exchange) : Basis := ⟨(metalBase x).gross,(metalBase x).excluded⟩

theorem sales_exemption_by_value (x : Exchange) :
 salesRemainder (receiptsOfExchange x)=some (metalBase x).net :=
  (exempt_receipts_once ..).mpr ((metals_and_ordinary_goods x (metalBase x)).mp rfl).2.2.2

structure ThresholdUpdate where
 forYear : Nat
 currentApplicableDollarsNumerator : Nat
 currentApplicableDollarsDenominator : Nat
 ftb17041InflationMultiplierNumerator : Nat
 ftb17041InflationMultiplierDenominator : Nat
 operativeDollars : Nat
 regulationEffective : Option California.Date
 deriving Repr,ToJson,FromJson

def projected (u : ThresholdUpdate) :=
 u.currentApplicableDollarsNumerator*u.ftb17041InflationMultiplierNumerator

def divisor (u : ThresholdUpdate) :=
 u.currentApplicableDollarsDenominator*u.ftb17041InflationMultiplierDenominator

def minimumChange (u : ThresholdUpdate) :=
 (500+max 1000 u.operativeDollars)*divisor u

def adjusted500 (u : ThresholdUpdate) :=
 500*((projected u + 250*divisor u)/(500*divisor u))

def firstEffective (u : ThresholdUpdate) : Option Nat :=
 if u.forYear=2023 then some 20230701 else
 if u.forYear<2023 then some (10000*u.forYear+101) else
 (u.regulationEffective.filter (·.valid)).map (fun d => (SalesAct.nextQuarter (SalesAct.nextQuarter d)).stamp)

def bulkIncrease (u : ThresholdUpdate) : Option (Nat × Option Nat) :=
 if u.forYear<1995 || divisor u=0 then none
 else if projected u < minimumChange u then some (u.operativeDollars,none)
 else some (adjusted500 u,firstEffective u)

theorem threshold_and_effective_quarter (x : ThresholdUpdate) (v : Nat × Option Nat) :
 bulkIncrease x=some v ↔ x.forYear≥1995 ∧ divisor x>0 ∧
   ((projected x < (max x.operativeDollars 1000+500)*divisor x ∧ v=(x.operativeDollars,none)) ∨
    (projected x ≥ (max x.operativeDollars 1000+500)*divisor x ∧ v.1=adjusted500 x ∧ v.2=firstEffective x)) := by
 cases v
 simp [bulkIncrease,minimumChange,Nat.add_comm,Nat.max_comm];grind

def discountMetal (fraction : Nat) : Exchange :=
 ⟨[⟨.nonMonetizedGold,150000,140000⟩,⟨.numismaticCoin,49999+fraction,49000⟩,
   ⟨.other,50000,50000⟩],true⟩

def simulatedAdjustment (n : Nat) : ThresholdUpdate :=
 ⟨2025,2000,1,n,100000,2000,some ⟨2025,1,15⟩⟩
end TaxLaw.SaleExemptionsLaw
