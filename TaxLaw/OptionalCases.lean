import TaxLaw.OptionalDuty
namespace TaxLaw.OptionalSales
open Lean
-- Synthetic personal cash and documented sales. Dates in the tax
-- worksheet are independent of payment dates and item location.
def LA : Place := .california (.verifiedCity "Los Angeles" "Los Angeles")
def SF : Place := .california (.verifiedCity "San Francisco" "San Francisco")

def record (home : Place) (e : Election) : Record := ⟨home,[],[],true,true,e⟩
def payment (id : Nat) (kind : Item) (ppm : Nat) : Charge :=
  ⟨id,⟨2025,3,13⟩,kind,true,true,false,true,.retail true,95000,ppm,2000000,2*ppm,0⟩

def elsewhere (s : State) (w : Outside) : Request :=
  ⟨⟨.single,99999,⟨1,0,5000,5000,0⟩,1,false,none⟩,record (.outside s w) .table⟩

def interstate : Request :=
  let r := elsewhere .OR .noLocal
  {r with record := {r.record with changes := [⟨⟨2025,9,1⟩,SF⟩]}}

def sample (e : Election) (here : Place := LA) : Joint :=
  {taxpayer := (SALT.sample 0).income, sales := record here e}

def travel : Joint :=
  let x := sample .table
  {x with sales := {x.sales with changes := [⟨⟨2025,9,1⟩,SF⟩]}}

def build (contractAgrees : Bool) : Joint :=
  let x := sample .table
  let receipt := payment 3 (.home .majorRenovation (.contractor true contractAgrees true)) 95000
  {x with sales := {x.sales with charges := [receipt]}}

def specialRate (e : Election) : Joint :=
  let x := sample e
  let entries := [payment 1 (.vehicle true) 120000,payment 2 .boat 120000,
                  payment 3 .ordinary 95000,payment 4 .food 50000]
  {x with sales := {x.sales with charges := entries}}

def buyCar (e : Election) (useTax includeOther : Bool) : Connected :=
  let src := if useTax then Cases.nextSale else Cases.localSale
  let seller := {src with
    price := {money := 6000000}
    deliveryCountedCents := 6000000
    inOrDeliveredCountedCents := 6000000
    dischargedUseCents := if useTax then 585000 else 0}
  let entries := if includeOther then [payment 2 .ordinary 95000] else []
  let x := sample e
  ⟨{x with sales := {x.sales with charges := entries}},
    ⟨1,.vehicle false,seller,true,⟨2025,8,1⟩,585000⟩⟩

structure ProjectCost where
  query : Joint
  taxInclusiveCents : Nat
  singleEligibleProjectAndValueVerified : Bool
  deriving FromJson,ToJson,Repr

structure Basis where
  income : Return
  federalProjectBasisCents : Option Nat
  deriving ToJson,Repr

def project (x : ProjectCost) : Except String Basis :=
  (joint x.query).map fun r => ⟨r,homeBasis r x.taxInclusiveCents x.singleEligibleProjectAndValueVerified⟩

def projectCase (authorized : Bool) : ProjectCost := ⟨build authorized,2190000,true⟩

-- IRS examples pp. 5–6. The locality's rate is printed to three
-- decimal percentage points in those examples.
theorem irs_examples :
    let days1 := offset ⟨2025,9,1⟩
    let days2 := 365-days1
    (rounded (500*days1) 365, rounded (400*days2) 365) = (333,134) ∧
    (rounded (100*days1) 365, rounded (150*days2) 365) = (67,50) ∧
    rounded (1000*273+1750*92) 365 = 1189 ∧
    (rounded (1000*days1) 365, rounded (1750*days2) 365) = (666,585) := by decide +kernel

theorem refund_consumption :
    let a := {payment 7 (.vehicle false) 120000 with paidCents := 300000, sameYearRefundCents := 60000}
    reconciled a ∧ supplement a = 190000 ∧
    actual {a with item := .boat} = 0 ∧
    actual {a with nature := .useOrStorageOrConsumption false} = 0 := by decide +kernel
end TaxLaw.OptionalSales
