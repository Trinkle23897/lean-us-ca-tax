import TaxLaw.DebtDisposition
import TaxLaw.TimeValueCharacter

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

structure RateFamily where
  ordinary : Nat
  leaseback : Nat
  conversion : Nat
  deriving Repr, DecidableEq, ToJson
structure RateMonth where
  short : RateFamily
  middle : RateFamily
  long : RateFamily
  deriving Repr, DecidableEq, ToJson

/-- IRS Table 1, semiannual column (100%, 110%, 120%), basis
    points. November 2024 through December 2025 in month order.
    Each entry identifies its published Revenue Ruling. -/
def saleRateMonths : List RateMonth :=
  [
   -- 24-24
   ⟨⟨396,436,475⟩,⟨367,404,440⟩,⟨411,452,493⟩⟩,
   -- 24-26
   ⟨⟨425,468,510⟩,⟨414,455,497⟩,⟨448,493,538⟩⟩,
   -- 25-01
   ⟨⟨428,471,514⟩,⟨420,462,504⟩,⟨448,493,538⟩⟩,
   -- 25-05
   ⟨⟨429,472,515⟩,⟨447,492,536⟩,⟨480,528,576⟩⟩,
   -- 25-06
   ⟨⟨426,469,511⟩,⟨441,485,529⟩,⟨476,524,571⟩⟩,
   -- 25-08
   ⟨⟨412,453,494⟩,⟨417,459,500⟩,⟨456,502,547⟩⟩,
   -- 25-10
   ⟨⟨401,441,481⟩,⟨406,447,487⟩,⟨457,503,548⟩⟩,
   -- 25-12
   ⟨⟨396,436,475⟩,⟨403,443,484⟩,⟨471,518,565⟩⟩,
   -- 25-13
   ⟨⟨408,449,490⟩,⟨415,457,498⟩,⟨484,532,581⟩⟩,
   -- 25-14
   ⟨⟨399,439,479⟩,⟨402,442,482⟩,⟨476,524,571⟩⟩,
   -- 25-17
   ⟨⟨396,436,475⟩,⟨400,440,480⟩,⟨477,525,572⟩⟩,
   -- 25-19
   ⟨⟨377,415,452⟩,⟨383,421,460⟩,⟨468,515,562⟩⟩,
   -- 25-21
   ⟨⟨366,403,439⟩,⟨379,417,455⟩,⟨457,503,548⟩⟩,
   -- 25-24
   ⟨⟨363,399,436⟩,⟨375,413,450⟩,⟨450,495,540⟩⟩]

def debtBand (months : Nat) (rates : RateMonth) :=
  if months ≤ 36 then rates.short else if months ≤ 108 then rates.middle else rates.long

def spotAFR (d : Date) (months : Nat) : Option RateFamily := do
  guard (d.valid2025 && months>0)
  return debtBand months (← saleRateMonths[d.month+1]?)

/-- The term incorporates renewal rights and, for installments,
    uses weighted average maturity rounded up to the next month. -/
def threeMonthAFR (endMonth : Date) (months : Nat) (lease : Bool) : Option Nat := do
  guard (endMonth.valid2025 && months>0)
  let three := (saleRateMonths.drop (endMonth.month-1)).take 3
  let values := three.map (fun r =>
    let k := debtBand months r
    if lease then k.leaseback else k.ordinary)
  values.min?

def saleAFR (binding : Option Date) (closing : Date) (months : Nat) (lease : Bool) : Option Nat := do
  guard (binding.all (fun d => d.stamp ≤ closing.stamp))
  let sold ← threeMonthAFR closing months lease
  let contract ← binding.mapM (fun d => threeMonthAFR d months lease)
  return min sold (contract.getD sold)

def startConversion (profile : ConversionInvestment) (d : Date) (lengthMonths : Nat) :
    Option ConversionInvestment := do
  let rate ← spotAFR d lengthMonths
  let term := profile.transaction
  guard (profile.dailyIndefinite.isNone && 6*term.completedHalfYears ≤ lengthMonths)
  return {profile with transaction := {term with semiannual120PercentAFRNominalBP := rate.conversion}}

structure FutureInstallment where
  dollars : Nat
  afterHalfYears : Nat
  deriving Repr, ToJson, FromJson

def lastInstallment (p : List FutureInstallment) := ((p.map (·.afterHalfYears)).max?).getD 0

/-- Common denominator. Compare before rounding. The original
    debt APIs and return entries use whole dollars. -/
def installmentPrice (p : List FutureInstallment) (rate : Nat) : Nat × Nat :=
  let term := lastInstallment p
  let k := 20000+rate
  let top := (p.map (fun n => n.dollars*20000^n.afterHalfYears*k^(term-n.afterHalfYears))).sum
  (top,k^term)

inductive SellerExemption where
  | none | residence | market | contingentPatent | relatedLand
  | farmer | farmCorporation | farmPartnership
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AvoidanceSituation where
  | shelter | recentSale | nonrecourse | beyondUsefulLife | prescribed
  deriving Repr, DecidableEq, ToJson, FromJson

/-- One sale financed by a fixed note. Contract amounts are in
    dollars. Aggregate for the §250,000 and related principal tests
    using other instruments and the FMV of other consideration. -/
structure SaleFinancing where
  sale : Date
  binding : Option Date
  termForAFRMonths : Nat
  stated : Nat
  statedRedemption : Nat
  payments : List FutureInstallment
  otherNotePrincipal : Nat := 0
  otherNotePayments : Nat := 0
  otherValue : Nat := 0
  new38Property : Bool := false
  leaseback : Bool := false
  exemption : SellerExemption := .none
  farmPriceCeiling : Option Nat := none
  abuseNetValue : Option (AvoidanceSituation × Nat) := none
  assumed : Bool := false
  propertySubjectToDebt : Bool := false
  termsOrNatureChanged : Bool := false
  borrowerPersonalUse : Bool := false
  qualifyingCashLender : Bool := false
  jointElection : Bool := false
  transferredToAccrualTaxpayer : Bool := false
  sameTransactionScheduleAndTermVerified : Bool
  deriving Repr, ToJson, FromJson

def changedAssumption (x : SaleFinancing) :=
  !(x.assumed || x.propertySubjectToDebt) || x.termsOrNatureChanged

def pricingFacts (x : SaleFinancing) : Option Markets.SellerNote := do
  let rate ← saleAFR x.binding x.sale x.termForAFRMonths x.leaseback
  let last := lastInstallment x.payments
  let total := (x.payments.map (·.dollars)).sum
  let principal := x.stated+x.otherNotePrincipal
  let kind := x.exemption
  let farm := [SellerExemption.farmer,.farmCorporation,.farmPartnership].contains kind
  guard (x.sameTransactionScheduleAndTermVerified && last>0 && last≤100 &&
    x.stated ≤ x.statedRedemption && x.statedRedemption ≤ total &&
    x.otherNotePrincipal ≤ x.otherNotePayments && (farm || x.farmPriceCeiling.isNone))
  let net := x.abuseNetValue.map (·.2)
  let info : Markets.SellerNote :=
    ⟨!x.new38Property && !x.leaseback,principal,total+x.otherNotePayments+x.otherValue,
     x.statedRedemption,x.stated,false,rate,0,net,last>1,x.farmPriceCeiling,
     !(farm || kind == .none) || !changedAssumption x,x.qualifyingCashLender,x.jointElection⟩
  let (n,d) := installmentPrice x.payments (Markets.semiannualTestRate info)
  let value := (n+d/2)/d
  let adequate := match net with | none => decide (x.stated*d ≤ n) | some v => decide (x.stated ≤ v)
  return {info with adequateInterest := adequate,presentValueAtRequiredRate := value}

def decemberInstallment (lease : Bool) : SaleFinancing :=
  {sale := ⟨2025,12,5⟩,binding := some ⟨2025,1,31⟩,termForAFRMonths := 24,
   stated := 300000,statedRedemption := 300000,payments := [⟨300000,4⟩],
   leaseback := lease,qualifyingCashLender := true,sameTransactionScheduleAndTermVerified := true}

theorem compare_afr_windows_and_terms :
    threeMonthAFR ⟨2025,1,20⟩ 36 false = some 396 ∧
    threeMonthAFR ⟨2025,1,20⟩ 37 false = some 367 ∧
    threeMonthAFR ⟨2025,1,20⟩ 109 false = some 411 ∧
    (pricingFacts (decemberInstallment false)).map Markets.semiannualTestRate = some 363 ∧
    (pricingFacts (decemberInstallment true)).map Markets.semiannualTestRate = some 399 ∧
    (startConversion (accruedForward 0) ⟨2025,1,1⟩ 18).map
      (·.transaction.semiannual120PercentAFRNominalBP) = some 514 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
