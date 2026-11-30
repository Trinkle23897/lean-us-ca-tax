import TaxLaw.StateRetailTaxLayers
import TaxLaw.FoodAndDiningRelief
import TaxLaw.FoodServiceProviders
import TaxLaw.FoodFreightAndHygiene
import TaxLaw.CalFreshAllocation

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
def retailExempt (b : Bool) := regionalRow b "Sale and use exempt."
def retailCriterion (b : Bool) := regionalRow b "Satisfies this condition."

def foodCounterRows (src : String) (x : Dine.Counter) : Plan RegionalEffect :=
  let s := x.sale
  let item := s.item
  let valid := x.date.valid && Dine.actualSize s.serving
  let total := x.total.filter (fun v => v.gross > 0)
  let c := Dine.claim x
  let food := Dine.foodProduct item == some true
  let row := fun b => regionalRow (valid && b)
  let included := fun b => row (food && b) "Included food product."
  let bar := fun b => row b "General food exemption barred."
  ⟨src,[retailExempt (valid && c.exempt6359 == some true) ++
      seek (!valid || c.exempt6359.isNone) "Check classification, serving size, seller tests and documentation.",
    included true,included (item matches .pantry _),
    included ((item matches .dairy) || (item matches .similarMilkDrink ..)),
    included (item matches .drink _),included (item matches .formula _),
    regionalRow true "Infant formula paragraph declaratory of existing law.",
    bar (Dine.foodProduct item == some false),bar ((Dine.exclusionGrounds item).contains 8),
    bar ((Dine.exclusionGrounds item).contains 9),regionalRow true "Subdivision (c) declaratory.",
    bar (Dine.exception x),bar s.servedAsMeal,bar (Dine.usesTables s.facility),
    bar (Dine.driveIn s.parking (Dine.suitable s.serving)),bar (Dine.admission s.door),
    row s.vending "Separate vending machine rules.",bar (Dine.sixth s x.tests == some true),
    row (total.bind Dine.Totals.testA == some true) "Food receipts over 80%.",
    row (total.any Dine.Totals.testB) "Specified taxable sales over 80% of retail food sales.",
    bar (Dine.taxableHeat s.style s.temperature),
    row (Dine.taxableHeat s.style s.temperature) "Hot food or included combination.",
    row (Dine.separate s) "Documented separate accounting overrides only the 80/80 test." ++
      row c.revoked "Election revoked for inadequate records."]⟩

inductive SchoolMealSeller where
  | school | district | studentOrganization | pta | blindVendorUnder19153And19625 | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure StudentSale where
  provider : SchoolMealSeller
  toStudent : Bool
  meal : Bool
  humanFood : Option Dine.Product
  consumptionVenue : Products.Entrance
  deriving Repr, ToJson, FromJson
def studentFood (p : StudentSale) :=
  p.meal || p.humanFood.bind Dine.foodProduct == some true
def mealEligible6363 (p : StudentSale) :=
  studentFood p && mealEffect "6363" (.school (p.provider != .other) p.toStudent p.consumptionVenue) == some .exemptBoth
def studentMealRows (src : String) (p : StudentSale) : Plan RegionalEffect :=
  ⟨src,[retailExempt (mealEligible6363 p) ++ seek (!p.meal && (p.humanFood.bind Dine.foodProduct).isNone)
      "Classify human food under §6359.",
    regionalRow (p.consumptionVenue != .noCharge && p.consumptionVenue != .nationalOrStateParkOrMonument)
      "Charged admission bars this exemption."]⟩

structure ReligiousMeal where
  propertyExemptArticleXIII3f : Bool
  servesMealOrHumanFood : Bool
  conductsOrSponsorsGathering : Bool
  fundraiserForActivities : Bool
  revenueUsedForActivities : Bool
  deriving Repr, ToJson, FromJson
def religiousMealRows (src : String) (p : ReligiousMeal) : Plan RegionalEffect :=
  let a := mealEffect src (.worship p.propertyExemptArticleXIII3f
     (p.conductsOrSponsorsGathering && p.fundraiserForActivities) p.revenueUsedForActivities)
  ⟨src,[retailExempt (p.servesMealOrHumanFood && a == some .exemptBoth),
    regionalRow p.propertyExemptArticleXIII3f "Religious organization."]⟩

def residentMealRows (src : String) (p : ResidentOrder) : Plan RegionalEffect :=
  let a := nursingDinner p
  let b := a == some .exemptBoth
  let row := fun f => retailCriterion (b && f)
  let site := p.facility
  ⟨src,[retailExempt b ++ seek a.isNone "Verify meal date.",
    row (site matches .health1250 ..),row (site matches .community1502 ..),row (site matches .residential1569 ..),
    row (site matches .residence ..),row (site matches .recovery11834 true _),row (site matches .recovery11834 false _)]⟩

def produceShippingRows (src : String) (p : PackedFreight) : Plan RegionalEffect :=
  let b := packingRelief src p == some .exemptBoth
  ⟨src,[retailExempt b,retailCriterion (b && (p.aid matches .carbonDioxide false)),
    retailCriterion (b && (p.aid matches .atmosphereEnclosure false))]⟩
structure PackedSale where
  normallyReturnedForReuse : Bool
  soldEmptyToPackAndSellWithContents : Bool
  soldFullAndContentsExcludedFromMeasure : Bool
  fullRetailOrResoldForRefill : Bool
  soldOrLeasedEmptyForShippingFoodToBeSold : Bool
  deriving Repr, ToJson, FromJson
def packageSaleRows (src : String) (x : PackedSale) : Plan RegionalEffect :=
  let r := x.normallyReturnedForReuse
  let a := !r && x.soldEmptyToPackAndSellWithContents
  let b := x.soldFullAndContentsExcludedFromMeasure
  let c := r && x.fullRetailOrResoldForRefill
  let d := x.soldOrLeasedEmptyForShippingFoodToBeSold
  ⟨src,[retailExempt (a || b || c || d),retailCriterion a,retailCriterion b,retailCriterion c,retailCriterion d,
    regionalRow true (if r then "Returnable container." else "Nonreturnable container.")]⟩

structure FoodBenefitPeriod where
  basket : Basket
  periodBenefitsRedeemed : Nat
  boardMethodAvailable : Bool
  proposedDeduction : Nat
  deriving Repr, ToJson, FromJson
def benefitPeriodRows (src : String) (p : FoodBenefitPeriod) : Plan RegionalEffect :=
  let q := p.basket
  let a := foodStamps q
  let r := a.getD ⟨0,0,0,0⟩
  let alt := alternativeDeduction (p.boardMethodAvailable,p.periodBenefitsRedeemed,p.proposedDeduction)
  let ok := a.isSome && q.qualifyingBenefits ≤ p.periodBenefitsRedeemed
  let endDate := q.federalRepealEffective.map (fun d => Procedure.months {d with day := 1} 1)
  let amount := regionalAmount a.isSome
  ⟨src,[regionalRow a.isSome "Benefits exempt." ++ amount r.exemptUnder6373 ++
      seek (!completeBasket q) "Reconcile total, otherwise taxable and qualifying CalFresh amounts.",
    regionalRow a.isSome "Benefits offset otherwise taxable items first. Applied benefits and taxable cash follow." ++
      amount r.statutoryBenefitsAppliedToTaxable ++ amount r.taxableCash,
    regionalRow (a.isSome && q.qualifyingBenefits > 0) "No tax or reimbursement surcharge on exempt consideration.",
    regionalRow (ok && alt.isSome) "Board alternative meets 2% minimum for redemption period." ++
      regionalAmount (ok && alt.isSome) (alt.getD 0) ++ seek (a.isSome && !ok) "Check period total.",
    regionalRow (completeBasket q && federalChange q) "Repealed." ++
      startsOn (q.federalRepealEffective.any Date.valid) (endDate.getD q.date)]⟩

def dairyStand : Dine.Counter := {restaurantSample .separatelyAccountedFullRecords with date := ⟨2026,9,27⟩}
def schoolTrip : StudentSale := ⟨.school,true,false,some .dairy,.nationalOrStateParkOrMonument⟩
theorem dining_election_and_venue :
    (Dine.claim dairyStand).exempt6359 = some true ∧
    (Dine.claim {dairyStand with sale := {dairyStand.sale with servedAsMeal := true}}).exempt6359 = some false ∧
    mealEligible6363 schoolTrip = true ∧
    mealEligible6363 {schoolTrip with consumptionVenue := .marinaCampgroundOrRV} = false ∧
    (foodStamps (groceries 5800)).map (·.taxableCash) = some 200 ∧
    alternativeDeduction (true,10000,199) = none := by decide +kernel
end TaxLaw.StateProcedureLaw
