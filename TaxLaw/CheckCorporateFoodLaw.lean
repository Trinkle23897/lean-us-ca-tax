import TaxLaw.CheckCorporatePredecessor
import TaxLaw.FoodAndDiningRelief

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open SaleExemptionsLaw (foodGrant foodDenial food_test food_exclusion)

def foodBefore1151 := "CA:6359@RTC6359.202143212"
def foodAfter1151 := "CA:6359@RTC6359.20266801"
def foodGap := "Food classification, serving size, sales tests for this premises and records for bulk or to-go sales"

structure FoodResult where
  grossReceiptsAndCaliforniaConsumptionExemptUnder6359 : Bool
  separateAccountingElectionRevoked : Bool
  deriving Repr, ToJson, DecidableEq

def dietaryClaim (x : Dine.Counter) : FoodResult :=
  let c := Dine.claim x
  ⟨c.exempt6359 == some true,c.revoked⟩

def FoodDetermination (x : Dine.Counter) (v : FoodResult) :=
  (v.grossReceiptsAndCaliforniaConsumptionExemptUnder6359 ↔ foodGrant x) ∧
  (v.separateAccountingElectionRevoked ↔ x.sale.election = .electedFailedRecords)

def foodSupported (x : Dine.Counter) :=
  Dine.actualSize x.sale.serving && (Dine.claim x).exempt6359.isSome

def foodSale2025 (x : Dine.Counter) :=
  requireFacts (foodSupported x) foodGap <| underText foodBefore1151 foodAfter1151 x.date (dietaryClaim x)

def DiningLaw (x : Dine.Counter) (y : Outcome (Enactment FoodResult)) :=
  Supported (Dine.actualSize x.sale.serving ∧ (foodGrant x ∨ foodDenial x)) foodGap
    (VersionOf (foodBefore1151 = ·) foodAfter1151 x.date (FoodDetermination x) y) y

theorem classified_and_substantiated (x : Dine.Counter) (y : Outcome (Enactment FoodResult)) :
    foodSale2025 x = y ↔ DiningLaw x y := by
  apply supported
  · simp only [foodSupported,←food_test,←food_exclusion,Bool.and_eq_true]
    cases (Dine.claim x).exempt6359 with
    | none => simp
    | some b => cases b <;> simp
  apply edition (by simp)
  rintro ⟨exempt,revoke⟩
  simp [dietaryClaim,FoodDetermination,←food_test,←Dine.revoked]
  grind

def foodAtCounter := rule DiningLaw foodSale2025 classified_and_substantiated
  (SaleExemptionsLaw.restaurantSample .separatelyAccountedFullRecords)

theorem records_remove_only_eighty_percent_test :
    foodSale2025 (SaleExemptionsLaw.restaurantSample .separatelyAccountedFullRecords) =
      .special ⟨foodBefore1151,false,⟨true,false⟩⟩ ∧
    foodSale2025 (SaleExemptionsLaw.restaurantSample .electedFailedRecords) =
      .special ⟨foodBefore1151,false,⟨false,true⟩⟩ := by decide +kernel

end TaxLaw.CheckCorporate
