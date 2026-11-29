import TaxLaw.EmployerServices

namespace TaxLaw.Production
open SourceReading Lean
open California (Date)

def enhanced (base prior cents : Nat) := DRD.ratio (15*(600-(prior-base))) 60000 cents
def recovery : Article "US:43" :=
  ⟨direct (fun _ : Nat => true) (enhanced 5912 7448)⟩

theorem oil_phased_out (cost : Nat) : enhanced 5912 7448 cost = 0 := by simp [enhanced,DRD.ratio]

structure Well where
  domesticOperatingInterestNot45K : Bool
  daysCapable : Nat
  marginal613A : Bool
  dailyBOE1000 : Nat
  waterBP : Nat
  gasThousandsCubicFeet : Nat
  btuPerThousand : Nat
  revenueShareBP : Nat
def qualifiedWell (w : Well) :=
  w.domesticOperatingInterestNot45K && w.btuPerThousand > 0 && 0 < w.daysCapable &&
  w.daysCapable ≤ 365 && w.revenueShareBP ≤ 10000 && w.waterBP ≤ 10000 &&
    (w.marginal613A || (w.dailyBOE1000 ≤ 25000 && 9500 ≤ w.waterBP))
def wellCredit (w : Well) :=
  let limit := 3*w.daysCapable*5800000 -- 1,095 BOE / 365 days
  let amount := min limit (w.gasThousandsCubicFeet*w.btuPerThousand)
  (0, DRD.ratio (79*w.revenueShareBP) (w.btuPerThousand*1000000) amount)
def gas2025 : Article "US:45I" := ⟨direct qualifiedWell wellCredit⟩

def historicalSales (specialCoke lateExtension : Bool) (opened : Nat) :=
  if specialCoke then (max 20060101 opened)+40000
  else if lateExtension then 20071231 else 20021231
def conversionK : Article "US:45K" :=
  ⟨direct (fun x : Bool × Bool × Nat => x.2.2 < 20100101)
     (fun x => historicalSales x.1 x.2.1 x.2.2)⟩

def secondBio : Article "US:40" :=
  ⟨direct (fun s : Nat × Nat × Nat => 2008 < s.1 && s.1 ≤ 2024)
    (fun s => DRD.ratio (101-s.2.2) 100 s.2.1)⟩
def oldAir : Article "US:40B" :=
  ⟨direct (fun s : Nat × Nat × Nat => 2023 ≤ s.1 && s.1 ≤ 2024 && 50 ≤ s.2.2)
    (fun s => DRD.ratio (125+min 50 (s.2.2-50)) 100 s.2.1)⟩

structure Sulfur where
  smallRefinerEligible : Bool
  certification : Option Bool
  sinceApplication : Nat
  gallons : Nat
  costs : Nat
  runs2002 : Nat
  previousCredits : Nat

def presumed (p : Sulfur) := p.certification.getD (p.sinceApplication > 60)
def diesel (x : Sulfur) :=
  let maxCost := DRD.ratio (50000-(x.runs2002-155000)) 200000 x.costs
  min (DRD.ratio 1 20 x.gallons) (maxCost-x.previousCredits)
def refinery : Article "US:45H" :=
  ⟨direct (fun p => p.smallRefinerEligible && presumed p) diesel⟩

theorem notice_controls (p : Sulfur) : presumed {p with certification := some false} = false := rfl

def maintained (milesThousandths expenses : Nat) :=
  min (DRD.ratio 2 5 expenses) (DRD.ratio 3500 1000 milesThousandths)
def rails : Article "US:45G" :=
  ⟨direct (fun x : Bool × Nat × Nat => x.1)
     (fun x => let n := maintained x.2.1 x.2.2; (n,n,"track basis reduced"))⟩

structure Batch where
  sale : Date
  gallons : Nat
  qualifiedSmallAgriculturalSale : Bool
  largestGroupAnnualCapacity : Nat
  annualGroupAlreadyUsedGallons : Nat
  exclusivelyNorthAmericanFeedstock : Bool
  separateEligible45Z : Bool
  qualifiedAviation : Bool
  meetsLaborOrTransition : Bool
  certifiedEmissionsThousandths : Nat
  calendarYearNoExciseOverlapSingleSaleOrUse : Bool
  deriving Repr, ToJson, FromJson

def perGallon (q : Batch) :=
  if q.largestGroupAnnualCapacity > 60000000 || !q.qualifiedSmallAgriculturalSale then 0
  else if q.sale.stamp < 20250701 then 10
  else if q.exclusivelyNorthAmericanFeedstock then 20 else 0
def agricultural (q : Batch) :=
  let v := min q.gallons (15000000-q.annualGroupAlreadyUsedGallons)
  DRD.ratio (perGallon q) 100 v
def eligiblePeriod (x : Batch) := x.sale.valid2025 && x.calendarYearNoExciseOverlapSingleSaleOrUse
def agriBiodiesel : Article "US:40A" := ⟨direct eligiblePeriod agricultural⟩

def fuelCents (aviation labor : Bool) :=
  if aviation then (if labor then 186 else 37) else if labor then 106 else 21
def factorTenths (m : Nat) := DRD.ratio 1 5000 (50000-m)
def transport (x : Batch) :=
  if !x.separateEligible45Z then 0 else
    DRD.ratio (fuelCents x.qualifiedAviation x.meetsLaborOrTransition *
      factorTenths x.certifiedEmissionsThousandths) 1000 x.gallons
def fuels : Article "US:45Z" := ⟨direct eligiblePeriod transport⟩

structure Produced where
  smallRateCents : Nat
  smallAmount : Nat
  fuelRateCents : Nat
  emissionFactorTenths : Nat
  cleanAmount : Nat
  beforeGeneralLimits : Nat
  deriving Repr, DecidableEq, ToJson

def sold (q : Batch) : Except String Produced := do
  if !eligiblePeriod q || q.annualGroupAlreadyUsedGallons > 15000000 ||
      (q.qualifiedAviation && q.qualifiedSmallAgriculturalSale) then
    throw "Confirm 2025 sale/use, registration, producer, feedstock, labor exception, facility qualification, rates, nonnegative emissions and group caps"
  let a := agricultural q
  let b := transport q
  return ⟨perGallon q,a,fuelCents q.qualifiedAviation q.meetsLaborOrTransition,
    factorTenths q.certifiedEmissionsThousandths,b,a+b⟩

def supply (july region : Bool) (prior := 14900000) : Batch :=
  ⟨if july then ⟨2025,7,1⟩ else ⟨2025,6,30⟩,200000,true,60000000,prior,region,
    true,false,true,25000,true⟩

theorem june_july :
    agricultural (supply false false) = 10000 ∧ agricultural (supply true false) = 0 ∧
    agricultural (supply true true) = 20000 ∧ transport (supply true true) = 106000 :=
  by decide +kernel

structure Community where
  issuanceQualifies : Bool
  percentageGrossAssets : Nat
  otherwiseSubstantiallyAll : Bool
  originalPrice : Nat
  stillHeldOnAnniversary : Bool
  yearsSinceIssue : Nat
  noLongerQualifiedNoLongerInvestedOrRedeemed : Bool
  previousCreditsUsed : Nat
  interestFromPriorDueDates : Nat
def marketPct (age : Nat) := if age < 3 then 5 else if age < 7 then 6 else 0
def communityCredit (p : Community) :=
  if p.yearsSinceIssue < 7 && p.noLongerQualifiedNoLongerInvestedOrRedeemed then
    (0,p.previousCreditsUsed+p.interestFromPriorDueDates)
  else
    let valid := p.stillHeldOnAnniversary && (p.percentageGrossAssets ≥ 85 || p.otherwiseSubstantiallyAll)
    (if valid then DRD.ratio (marketPct p.yearsSinceIssue) 100 p.originalPrice else 0,0)
def lowIncomeMarkets : Article "US:45D" := ⟨direct Community.issuanceQualifies communityCredit⟩

theorem seven_allowances : ((List.range 7).map marketPct).sum = 39 ∧ marketPct 7 = 0 :=
  by decide +kernel

end TaxLaw.Production
