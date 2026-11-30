import TaxLaw.ReadingEveryParagraph
import TaxLaw.CreditAfterCarDelivery
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
inductive VehicleLawEffect where
  | computed (credit : Option CarPayment)
  | date (day : California.Date)
  | income (magi : Int)
  | limits (current previous : Int)
  | passes (condition : Bool)
  | dollars (amount : Nat)
  | priceCents (amount : Nat)
  | wattHours (capacity : Nat)
  | percentage (rate : Nat)
  | proportion (numerator denominator : Nat)
  | mayRevoke | review
  | instruction (text : String)
  deriving Repr,DecidableEq,ToJson

def previouslyOwned (sale : Receipt8936) (car : PreviousCar) : Plan VehicleLawEffect :=
  let p := sale.owner
  let v := car.vehicle
  let result := usedGrant sale car
  let joint := p.current.status == .mfj || p.current.status == .qss
  ⟨"US:25E",[
    [clause True False (.computed result)],
    [clause True False (.dollars 4000)],
    [clause True False (.dollars ((usedSalePrice car.pricing*3+500)/1000))],
    [clause True False (.passes (buyerMAGI sale false))],
    [clause True False (.income (min p.current.income.withExclusions p.previous.income.withExclusions))],
    [clause True False (.income p.current.income.withExclusions)],
    [clause True False (.income p.previous.income.withExclusions)],
    [clause True False (.limits (autoLimit false p.current.status) (autoLimit false p.previous.status))],
    [clause True False (.instruction "If status changed apply each year's own threshold and accept either qualifying year.")],
    [clause joint False (.dollars 150000)],
    [clause (p.current.status = .hoh) False (.dollars 112500)],
    [clause (¬joint ∧ p.current.status ≠ .hoh) False (.dollars 75000)],
    [clause True False (.income p.current.income.withExclusions)],
    [clause True False (.passes (eligibleBuyerE p car sale.dates.delivery && previouslyQualified sale.seller sale.dates car))],
    [clause True False (.passes (previouslyQualified sale.seller sale.dates car))],
    [clause True False (.passes (car.modelYear+2 ≤ (acquired sale.dates).year))],
    [clause True False (.passes (car.originalUseBySomeoneElse))],
    [clause True False (.passes (certifiedSale sale.seller car))],
    [clause True False (.passes (plugVehicle v || (roadVehicle v && v.ratedPounds<14000 && poweredByCell v)))],
    [clause True False (.passes (plugVehicle v && reports8936 false sale.seller))],
    [clause True False (.passes (poweredByCell v && roadVehicle v && v.ratedPounds<14000))],
    [clause True False (.passes (poweredByCell v))],
    [clause True False (.passes (v.ratedPounds<14000))],
    [clause True False (.passes (certifiedSale sale.seller car))],
    [clause True False (.passes (licensed sale.seller.license))],
    [clause True False (.passes (usedSalePrice car.pricing≤2500000)),
     clause True False (.priceCents (usedSalePrice car.pricing))],
    [clause True False (.passes (car.firstTransferSince20220816Confirmed))],
    [clause True False (.passes (eligibleBuyerE p car sale.dates.delivery))],
    [clause True False (.passes (p.individual))],
    [clause True False (.passes (p.forUseOrForNewCarLease && !p.buyingToResell))],
    [clause True False (.passes (!car.dependent151))],
    [clause True False (.passes (!priorSaleBars car sale.dates.delivery))],
    [clause True False (.passes (roadVehicle v)),
     clause True False (.wattHours v.usableFromFullChargeWh)],
    [clause True False (.passes (vinFiled p))],
    [clause True False (.computed result),
     clause p.selected179Expense False (.instruction "Allocate any §179 deduction and §50 exclusions independently.")],
    [clause p.transfer.isSome False (.computed result)],
    [clause True False (.date (acquired sale.dates)),
     clause ((acquired sale.dates).stamp>20250930) False (.dollars 0)]]⟩

theorem prior_purchase_exact (prior sale : California.Date) :
    precedingThreeYears sale prior ↔
      prior.stamp≤sale.stamp ∧ sale.stamp < prior.stamp+30000 := by
  simp [precedingThreeYears]

theorem no_use_after_outside_matches (buyer : VehicleBuyer) (factory : Bool)
     (amount : Nat) (event : AfterSale) (h : buyer.transfer=none) :
    assignCar buyer factory amount false event = zeroCar := by
  simp [assignCar,h]
end TaxLaw.HouseholdCreditsLaw
