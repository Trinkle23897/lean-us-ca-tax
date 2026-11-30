import TaxLaw.BusinessCreditEffects
import TaxLaw.FuelCredit

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

/-- One interest in one well for a tax year beginning in 2025.
    A mixed well that exhausts the limit needs the amount of that
    limit assigned to oil, in BTU equivalents. -/
structure MarginalProduction where
  domestic : Bool
  operatingInterest : Bool
  eligible45K : Bool
  forgo45K : Bool
  marginal613A : Bool
  dailyBOE1000 : Nat
  waterBps : Nat
  yearDays : Nat
  capableEveryDay : Bool
  productionDays : Nat
  oilBarrels : Nat
  gasMcf : Nat
  btuPerMcf : Nat
  totalLimitAssignedToOilBtu : Option Nat
  multipleOwners : Bool
  ownProductionBps : Nat
  shareOfOperatingRevenueBps : Nat
  deriving Repr, ToJson, FromJson

def producing (x : MarginalProduction) :=
  if x.capableEveryDay then x.yearDays else x.productionDays
def eligibleBtu (x : MarginalProduction) := 3 * producing x * 5800000
def oilBtu (x : MarginalProduction) := x.oilBarrels * 5800000
def gasBtu (x : MarginalProduction) := x.gasMcf * x.btuPerMcf
def oversupplied (x : MarginalProduction) := decide (oilBtu x + gasBtu x > eligibleBtu x)
def oilShare (x : MarginalProduction) :=
  if oversupplied x then x.totalLimitAssignedToOilBtu.getD (min (oilBtu x) (eligibleBtu x))
  else oilBtu x
def gasShare (x : MarginalProduction) := min (gasBtu x) (eligibleBtu x - oilShare x)
def operatingShare (x : MarginalProduction) :=
  if x.multipleOwners then
    if oversupplied x then x.shareOfOperatingRevenueBps else x.ownProductionBps
  else 10000

def interestKnown (x : MarginalProduction) :=
  0 < x.yearDays && x.yearDays ≤ 365 && x.productionDays ≤ x.yearDays &&
    (x.gasMcf == 0 || x.btuPerMcf > 0) && x.waterBps ≤ 10000 && operatingShare x ≤ 10000 &&
    (!oversupplied x || oilBtu x == 0 || gasBtu x == 0 || x.totalLimitAssignedToOilBtu.isSome) &&
    oilShare x ≤ min (oilBtu x) (eligibleBtu x) &&
    oilShare x + gasShare x == min (eligibleBtu x) (oilBtu x + gasBtu x)

def marginalWell (x : MarginalProduction) := Production.Well.mk
  (x.domestic && x.operatingInterest && (!x.eligible45K || x.forgo45K))
  (producing x) x.marginal613A x.dailyBOE1000 x.waterBps x.gasMcf
  (max 1 x.btuPerMcf) (operatingShare x)

def gasGrant (x : MarginalProduction) :=
  let w := marginalWell x
  if interestKnown x && Production.qualifiedWell w then
    if oilBtu x == 0 then (Production.wellCredit w).2
    else DRD.ratio (79*w.revenueShareBP) (w.btuPerThousand*1000000) (gasShare x)
  else 0

theorem production_combined_ceiling (x : MarginalProduction) (h : interestKnown x) :
    oilShare x + gasShare x ≤ eligibleBtu x := by
  simp only [interestKnown,Bool.and_eq_true,beq_iff_eq] at h
  omega

def marginalRows (x : MarginalProduction) : CreditRows :=
  let known := interestKnown x
  let qualifies := known && Production.qualifiedWell (marginalWell x)
  let both := x.dailyBOE1000 ≤ 25000 && x.waterBps ≥ 9500
  let cents := fun (n : Nat) => clause True False (CreditEffect.cents n)
  let amt := fun (n : Nat) => clause known False (CreditEffect.count n)
  [[money known (gasGrant x), clause (!known) False (.review "Confirm days, interest, BTU conversion and the allocation of the combined well limit.")],
   [cents 0,cents 79],
   [amt (oilShare x), amt (gasShare x), note known "Allowed production in BTU equivalents before multiplying by the operating share."],
   [note true "Use 2025 indexed rates."],
   [note true "Price and inflation adjustments precede multiplication by production."],
   [money true 3, note true "Unindexed oil amount per barrel."],
   [cents 50, note true "Unindexed amount per thousand cubic feet."],
   [cents 0,cents 79, note true "Oil fully phased out. Gas reference price is below its threshold."],
   [fractional true (15*15821) 10000,cents 264],
   [fractional true (3*15821) 10000,cents 52],
   [note true "Use the preceding calendar year."],
   [note true "Index 2004 amounts by 1.5821."],
   [note true "Use separate reference prices."],
   [cents 7448],
   [cents 164],
   [note known "Apply qualification and quantity limits by well."],
   [note qualifies "Domestic production from a qualified well."],
   [amt (3*producing x), note known "Annual ceiling of 1,095 BOE reduced pro rata."],
   [clause (known && x.yearDays < 365) False (.count (3*x.yearDays))],
   [clause (known && !x.capableEveryDay) False (.count (3*x.productionDays))],
   [note (x.domestic && (both || x.marginal613A)) "Domestic marginal well."],
   [note x.marginal613A "Section 613A(c)(6) marginal production."],
   [note both "Low volume and high water content."],
   [note (x.dailyBOE1000 ≤ 25000) "At most 25 BOE per day."],
   [note (9500 ≤ x.waterBps && x.waterBps ≤ 10000) "At least 95 percent water."],
   [note known "Apply §613A(e) definitions."],
   [clause (known && x.multipleOwners && oversupplied x) False (.rateBps (operatingShare x))],
   [note x.operatingInterest "Claim only operating-interest production."],
   [clause x.eligible45K x.forgo45K (.dollars 0)]]

def wetWell (water : Nat) : MarginalProduction :=
  ⟨true,true,false,false,false,25000,water,90,false,30,2,560,1000000,some 11600000,
   true,2500,5000⟩
theorem wet_well_and_short_year :
    gasShare (wetWell 9500) = 510400000 ∧ gasGrant (wetWell 9500) = 202 ∧
    gasGrant (wetWell 9499) = 0 ∧
    interestKnown {(wetWell 9500) with totalLimitAssignedToOilBtu := none} = false ∧
    gasGrant {(wetWell 9500) with eligible45K := true} = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
