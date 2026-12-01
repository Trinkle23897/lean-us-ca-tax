import TaxLaw.ReviewFederalBasics
import TaxLaw.PharmacyDisclosureDates

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (PharmacyCycle benefitReport pharmacyObligation)

/-- One original or refill claim for a covered item in the reporting period.
    Person numbers are opaque synthetic tokens used only for distinct counts.
    Amounts are cents. Allocate receipts to fills before reporting. -/
structure Dispensing where
  quantity : Nat
  daysSupply : Nat
  grossToPlan : Nat
  rebatesFeesDiscountsAndOtherReceipts : Nat
  outOfPocketUnderPlan : Nat
  deriving Repr, ToJson, FromJson

structure PeriodClaim where
  therapeuticClass : String
  ndc : String
  channel : String
  person : Nat
  dispensed : Option Dispensing
  tier : Option String
  utilizationMechanisms : List String
  deriving Repr, ToJson, FromJson

def planPrice (d : Dispensing) := (d.grossToPlan : Int) - d.rebatesFeesDiscountsAndOtherReceipts

def filingPeople (cs : List PeriodClaim) := (cs.map (·.person)).eraseDups.length
def actualFills (cs : List PeriodClaim) := cs.filterMap (·.dispensed)
def filledClaims (cs : List PeriodClaim) := cs.filter fun c => c.dispensed.isSome

def channelReport (allClaims : List PeriodClaim) (key : String × String) : Findings :=
  let claims := allClaims.filter fun c => (c.ndc,c.channel) == key
  let ds := actualFills claims
  let label := key.1 ++ " / " ++ key.2
  [give (.units (label ++ " people with a claim") (filingPeople claims)),
   give (.units (label ++ " total dosage units") (ds.map (·.quantity)).sum)] ++
  ds.flatMap fun d =>
    [give (.units (label ++ " units this fill") d.quantity),
     give (.units (label ++ " days supplied this fill") d.daysSupply),
     give (.units (label ++ " net plan cents this fill") (planPrice d))]

/-- Exact-size cohorts avoid assuming a proration convention for other lengths. -/
def sizeTotals (ds : List Dispensing) (days : Nat) : Int × Nat × Nat :=
  let same := ds.filter fun d => d.daysSupply == days
  ((same.map planPrice).sum,(same.map (·.outOfPocketUnderPlan)).sum,same.length)

def supplyAverage (ds : List Dispensing) (days : Nat) (groupName : String) : Findings :=
  let (plan,patients,n) := sizeTotals ds days
  [give (.units (groupName ++ " fills with " ++ toString days ++ " days of supply") n)] ++
  if n == 0 then [] else
    [give (.units "Net plan cents" plan), give (.units "Participant and beneficiary cents" patients),
     give (.ratio plan n), give (.ratio patients n), give (.ratio (plan + patients) n)]

def classReport (allClaims : List PeriodClaim) (groupName : String) : Findings :=
  let cs := allClaims.filter fun c => c.therapeuticClass == groupName
  let drugs := (cs.map (·.ndc)).eraseDups
  let ds := actualFills cs
  [give (.units (groupName ++ " distinct people with fills") (filingPeople (filledClaims cs)))] ++
  supplyAverage ds 30 groupName ++ supplyAverage ds 90 groupName ++
  [whenTrue (ds.any fun d => d.daysSupply != 30 && d.daysSupply != 90)
    (.missing "Applicable reporting convention for other supply lengths")] ++
  drugs.flatMap fun drug =>
    let entries := cs.filter (fun c => c.ndc == drug)
    let tiers := (entries.filterMap (·.tier)).eraseDups
    let controls := (entries.flatMap (·.utilizationMechanisms)).eraseDups
    [give (.units (groupName ++ " NDC " ++ drug ++ " people with fills")
      (filingPeople (filledClaims entries))),
     whenTrue (!tiers.isEmpty) (.duty ("Report tiers for " ++ drug ++ ": " ++ String.intercalate ", " tiers)),
     whenTrue (!controls.isEmpty) (.duty ("Report utilization controls for " ++ drug ++ ": " ++
       String.intercalate ", " controls))]

structure PeriodFiling where
  plan : PharmacyCycle
  claims : Option (List PeriodClaim)
  deriving Repr, ToJson, FromJson

def periodTerms (byClass : Bool) (q : PeriodFiling) : Findings :=
  withFact "Valid plan and contract dates and unique aggregate IDs" (pharmacyObligation q.plan) fun s =>
    [test "Detailed PBM report under §9826(b)(2)(A)" s.expanded] ++
    if !s.expanded then [] else
      [give (.duty "Disclose only summary health information to the plan under §9826(b)(4)")] ++
      withFact "Covered claims for this reporting period and applicable tier and utilization terms" q.claims fun cs =>
        if byClass then (cs.map (·.therapeuticClass)).eraseDups.flatMap (classReport cs)
        else
          let dispensed := (filledClaims cs).map (·.ndc)
          let relevant := cs.filter fun c => dispensed.contains c.ndc
          (relevant.map (fun c => (c.ndc,c.channel))).eraseDups.flatMap (channelReport cs)

def initialFill : PeriodClaim :=
  ⟨"X","00000-0001-00","retail",1,some ⟨30,30,2400,150,300⟩,some "A",["prior authorization"]⟩
def periodExample : List PeriodClaim :=
  [initialFill, {initialFill with dispensed := some ⟨90,90,6850,350,850⟩},
   {initialFill with person := 2, dispensed := none}]
def reportPharmacy (byClass : Bool) : Rule :=
  follow "Group plan, contract, enrollment and period claims" (periodTerms byClass)
    ⟨benefitReport 3,some periodExample⟩

theorem refills_and_unfilled_claims :
    filingPeople periodExample = 2 ∧ filingPeople (filledClaims periodExample) = 1 ∧
    ((actualFills periodExample).map (·.quantity)).sum = 120 ∧
    sizeTotals (actualFills periodExample) 90 = (6500,850,1) ∧
    sizeTotals (actualFills periodExample) 30 = (2250,300,1) := by decide +kernel

theorem renewal_before_effective_date :
    ((periodTerms true ⟨benefitReport 2, none⟩).map judge) =
      [.enacted (.finding "Detailed PBM report under §9826(b)(2)(A)" false)] :=
  by decide +kernel

def remunerationReview : Rule :=
  rule (fun lastReview : Option Date =>
    [give (.duty "Treasury defines remuneration by rule and reevaluates the definition every five years")] ++
    withFact "Date remuneration was defined or last reevaluated"
      (lastReview.filter (fun d => d.valid && d.stamp ≥ (⟨2026,2,3⟩ : Date).stamp))
      fun d => [give (.date (Procedure.months d 60))])
    (some ⟨2027,7,1⟩)

theorem remuneration_clock :
    remunerationReview.answer (some ⟨2027,8,3⟩) =
      [.enacted (.duty "Treasury defines remuneration by rule and reevaluates the definition every five years"),
       .enacted (.date ⟨2032,8,3⟩)] := by decide +kernel

/-- Published observations for one product and pricing unit. Each date
    denotes the pricing month. Availability is assessed on the dispensing date. -/
structure ListPrice where
  month : Date
  publishedByDispensing : Bool
  manufacturersUsListToWholesalersOrDirectPurchasers : Bool
  reportedInPricingPublication : Bool
  reflectsDiscountsRebatesOrReductions : Bool
  cents : Nat
  deriving Repr, ToJson, FromJson

def priceMonth (p : ListPrice) := p.month.year * 12 + p.month.month
def latestListPrices (dispensed : Date) (observations : List ListPrice) : List Nat :=
  let eligible := observations.filter fun p =>
    p.month.valid && priceMonth p ≤ dispensed.year * 12 + dispensed.month && p.publishedByDispensing &&
    p.manufacturersUsListToWholesalersOrDirectPurchasers && p.reportedInPricingPublication &&
    !p.reflectsDiscountsRebatesOrReductions
  let latest := (eligible.map priceMonth).foldl max 0
  ((eligible.filter fun p => priceMonth p == latest).map (·.cents)).eraseDups

def wacTerms (x : Date × List ListPrice) : Findings :=
  if !x.1.valid then [give (.missing "Valid dispensing date")]
  else match latestListPrices x.1 x.2 with
  | [] => [give (.missing "Published manufacturer list price for this product and unit")]
  | [n] => [give (.cents n)]
  | _ => [give (.conflict "Multiple published list prices for the latest month and same unit")]

def augustList : ListPrice := ⟨⟨2028,8,1⟩,true,true,true,false,12000⟩
def wholesalePrice : Rule :=
  follow "Dispensing date and published prices for one product in a common unit" wacTerms
    (⟨2028,8,3⟩,[augustList,{augustList with reflectsDiscountsRebatesOrReductions := true,cents := 9750}])

theorem list_price_precedes_discounts :
    latestListPrices ⟨2028,9,3⟩
      [augustList,⟨⟨2028,9,1⟩,true,true,true,true,9750⟩,
       {augustList with month := ⟨2028,7,1⟩,cents := 11900}] = [12000] ∧
    latestListPrices ⟨2028,8,3⟩ [augustList,{augustList with cents := 9800}] = [12000,9800] :=
  by decide +kernel

end TaxLaw.ReviewFederal
