import TaxLaw.ForeignProfit
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Overseas (BaseGroup)
inductive StatutoryInterest where
  | ordinary | portfolio881 | receivable864
  deriving Repr, ToJson, FromJson, DecidableEq
structure EarningsItem where
  item : BaseGroup
  usSource : Bool := false
  effective : Bool := false
  treatyExemptOrReducedApartFrom884 : Bool := false
  statutoryInterest : StatutoryInterest := .ordinary
  deriving Repr, ToJson, FromJson
def exemptConnected (x : EarningsItem) :=
  Overseas.exceptionECI x.usSource x.effective x.treatyExemptOrReducedApartFrom884
def exemptHighTax (x : EarningsItem) :=
  x.statutoryInterest != .portfolio881 && Overseas.highTax x.item
def regularFBC (x : EarningsItem) :=
  !exemptConnected x && (Overseas.basePart x.item.nature || x.statutoryInterest != .ordinary)
def totalsFBC (xs : List EarningsItem) := (xs.map (·.item.gross)).sum
structure CompanyThresholds where
  allGross : Nat
  regular : Nat
  highTaxUnderlying : Nat
  test : Overseas.Range
  includeOrdinary : Bool
  deriving Repr, DecidableEq, ToJson
def bases954 (xs : List EarningsItem) : CompanyThresholds :=
  let regular := xs.filter regularFBC
  let amount := totalsFBC regular
  let covered := totalsFBC (regular.filter exemptHighTax)
  let k := Overseas.bounds amount (totalsFBC xs)
  -- Reg. §1.954-1(d)(6) compares gross income underlying excluded
  -- net amounts with gross regular FBC and insurance income.
  ⟨totalsFBC xs,amount,covered,k,k == .full && 10*covered ≤ 9*amount⟩
def countedBeforeHighTax (b : CompanyThresholds) (p : EarningsItem) :=
  !exemptConnected p && (p.statutoryInterest != .ordinary ||
    (b.test != .deMinimis && (regularFBC p || b.includeOrdinary)))
def netOfItem (p : EarningsItem) := p.item.gross-p.item.allocableDeductions
def netFBC (b : CompanyThresholds) (p : EarningsItem) :=
  if countedBeforeHighTax b p && !exemptHighTax p then netOfItem p else 0
def earnedFBC (xs : List EarningsItem) := (xs.map (netFBC (bases954 xs))).sum
def earnedInsurance (xs : List EarningsItem) :=
  ((xs.filter (fun p => p.item.nature matches .insuranceSubject)).map (netFBC (bases954 xs))).sum
def validFBCItem (p : EarningsItem) :=
  p.item.allocableDeductions ≤ p.item.gross && (!p.item.electionAndRateEstablished || p.item.rateDenominator > 0)
def minimumInterestCase (k : StatutoryInterest) (rate : Nat) : List EarningsItem :=
  [{item := ⟨.passive true true,40000,4000,true,rate,1000⟩,statutoryInterest := k},
   {item := ⟨.other,960000,0,false,0,0⟩}]
def foreignHighTaxGross (n : Nat) : List EarningsItem :=
  [{item := ⟨.passive true true,n,2000,true,190,1000⟩},
   {item := ⟨.services true true false false,80000-n,0,false,0,0⟩},
   {item := ⟨.other,20000,0,false,0,0⟩}]
theorem thin_income_exceptions :
    earnedFBC (minimumInterestCase .ordinary 189) = 0 ∧
    earnedFBC (minimumInterestCase .receivable864 189) = 36000 ∧
    earnedFBC (minimumInterestCase .receivable864 190) = 0 ∧
    earnedFBC (minimumInterestCase .portfolio881 190) = 36000 := by decide +kernel
theorem additional_income_at_ninety :
    earnedFBC (foreignHighTaxGross 72000) = 28000 ∧
    earnedFBC (foreignHighTaxGross 72001) = 7999 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
