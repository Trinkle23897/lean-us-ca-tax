import TaxLaw.HomeEnergy
import TaxLaw.EducationCredits
import TaxLaw.DependentCare
import TaxLaw.HousingCredit

namespace TaxLaw.PersonalCredit
open SourceReading Lean TaxCode.Individual

-- Plug-in cars only, acquired, paid for and delivered within 2025.
-- Fractions refer to the regulatory denominators certified on this model.
structure UsedEV where
  modelYear : Nat
  qualifiedDealerSalePriceCents : Nat
  differentOriginalUserAndFirstQualifiedTransferSinceIRA : Bool
  noPriorCreditInThreeYears : Bool
  notAnotherPersonsDependent : Bool
  deriving Repr, ToJson, FromJson
structure FactoryEV where
  msrpCents : Nat
  classifiedVanSUVOrPickup : Bool
  firstUser : Bool
  northAmericaAssemblyNoFEOC : Bool
  mineralsBps : Nat
  componentsBps : Nat
  deriving Repr, ToJson, FromJson

inductive Purchase where
  | usedEV (v : UsedEV)
  | newEV (v : FactoryEV)
  deriving Repr, ToJson, FromJson

structure Buyer where
  filing : Filing
  magi : Int
  deriving Repr, ToJson, FromJson

def isUsed : Purchase → Bool
  | .usedEV _ => true
  | .newEV _ => false

def underLimit (car : Purchase) (person : Buyer) : Bool :=
  let usedLimit := match person.filing with
    | .mfj | .qss => 150000
    | .hoh => 112500
    | _ => 75000
  person.magi ≤ if isUsed car then usedLimit else 2*usedLimit

structure CarDates where
  bindingWrittenContract : California.Date
  firstPayment : California.Date
  delivery : California.Date
  deriving Repr, ToJson, FromJson

def validTransaction (x : CarDates) :=
  let a := x.bindingWrittenContract
  let b := x.firstPayment
  let c := x.delivery
  a.valid && b.valid && c.valid && a.year == 2025 && b.year == 2025 && c.year == 2025 &&
    a.stamp ≤ c.stamp && b.stamp ≤ c.stamp

def timelyCar (x : CarDates) :=
  validTransaction x && x.bindingWrittenContract.stamp ≤ 20250930 && x.firstPayment.stamp ≤ 20250930

def usedAmount (u : UsedEV) : Nat :=
  if u.modelYear + 2 ≤ 2025 && u.qualifiedDealerSalePriceCents ≤ 2500000 &&
      u.differentOriginalUserAndFirstQualifiedTransferSinceIRA && u.noPriorCreditInThreeYears &&
      u.notAnotherPersonsDependent then
    min 4000 ((u.qualifiedDealerSalePriceCents*3+500)/1000) else 0

def factoryAmount (v : FactoryEV) : Nat :=
  let cap := if v.classifiedVanSUVOrPickup then 8000000 else 5500000
  if v.msrpCents > cap || !v.firstUser || !v.northAmericaAssemblyNoFEOC ||
     v.mineralsBps > 10000 || v.componentsBps > 10000 then 0
  else (if v.mineralsBps ≥ 6000 then 3750 else 0) + (if v.componentsBps ≥ 6000 then 3750 else 0)

structure Car where
  dates : CarDates
  kind : Purchase
  grossWeightRatingPounds : Nat
  batteryWh : Nat
  manufacturerVehicleSpecsAndDomesticUseQualified : Bool
  vinAndRequiredReportsConfirmed : Bool
  noResaleOrPriorDuplicate : Bool
  current : Buyer
  previous : Buyer
  transferredFullAmountToEligibleDealer : Bool
  deriving Repr, ToJson, FromJson

def vehicleAmount (p : Car) : Nat :=
  if !timelyCar p.dates || p.grossWeightRatingPounds ≥ 14000 || p.batteryWh < 7000 ||
    !p.manufacturerVehicleSpecsAndDomesticUseQualified || !p.vinAndRequiredReportsConfirmed ||
    !p.noResaleOrPriorDuplicate then 0 else
    match p.kind with | .usedEV v => usedAmount v | .newEV v => factoryAmount v

structure Credit8936 where
  allowableBeforeTaxLimit : Nat
  claimedHere : Nat
  givenThroughDealer : Nat
  repayForIncome : Nat
  reduceFederalBasis : Option Nat
  deriving Repr, ToJson, DecidableEq

-- The transfer is not an extra refundable credit on the purchaser's 1040.
-- Income ineligibility requires repayment. An otherwise invalid transfer
-- needs review of the dealer, the election and the actual payment.
def carAllocation (amount room : Nat) (magi transfer : Bool) : Credit8936 :=
  if magi then
    if transfer then ⟨amount,0,amount,0,some amount⟩
    else ⟨amount,min room amount,0,0,some amount⟩
  else if transfer then ⟨0,0,amount,amount,none⟩ else ⟨0,0,0,0,some 0⟩

def carCredit (p : Car) (room : Nat) : Option Credit8936 :=
  let a := vehicleAmount p
  if !validTransaction p.dates || p.grossWeightRatingPounds == 0 ||
      (p.transferredFullAmountToEligibleDealer && a == 0) then none
  else some (carAllocation a room (underLimit p.kind p.current || underLimit p.kind p.previous)
                p.transferredFullAmountToEligibleDealer)

def usedCleanCar : Article "US:25E" :=
  ⟨direct (fun x : Car × Nat => isUsed x.1.kind) (fun x => carCredit x.1 x.2)⟩
def newCleanCar : Article "US:30D" :=
  ⟨direct (fun x : Car × Nat => !isUsed x.1.kind) (fun x => carCredit x.1 x.2)⟩

theorem dealer_not_twice (a room : Nat) (m transfer : Bool) :
    let p := carAllocation a room m transfer
    p.claimedHere ≤ room ∧ p.claimedHere+p.givenThroughDealer ≤ a ∧
    (transfer = true → p.claimedHere = 0) ∧
    (m = false → p.givenThroughDealer = p.repayForIncome) := by
  cases m <;> cases transfer <;> simp [carAllocation, Nat.min_le_left, Nat.min_le_right]

structure CarClaim where
  verifiedSingle35USWagesOnlySolePersonalEVNoOtherAdjustments : Bool
  vehicle : Car
  deriving Repr, ToJson, FromJson
structure CarReturn where
  timely : Bool
  credit : Credit8936
  owner : Personal.Output
  deriving Repr, ToJson

def claimEV (x : CarClaim) : Except String CarReturn := do
  let p := x.vehicle
  if !x.verifiedSingle35USWagesOnlySolePersonalEVNoOtherAdjustments ||
     p.current.filing != .single || p.current.magi < 0 then
    throw "Require a verified single US wage filer, one wholly personal plug-in, no competing credits"
  let t ← Personal.calculate (wageOnly p.current.magi.toNat)
  let some a := carCredit p t.federal.line.incomeTaxAfterCredits.toNat
    | throw "Review purchase and possession dates, dealer's actual payment, eligibility and transfer"
  if a.repayForIncome > 0 then
    throw s!"Repay {a.repayForIncome} of transferred credit on Schedule 2. Review before filing."
  return ⟨timelyCar p.dates,a,useFederal t a.claimedHere⟩

def evExample (timely : Bool) : CarClaim :=
  let d : CarDates := ⟨⟨2025,9,30⟩, if timely then ⟨2025,9,30⟩ else ⟨2025,10,1⟩,⟨2025,11,15⟩⟩
  ⟨true,⟨d,.usedEV ⟨2023,2500000,true,true,true⟩,4300,65000,true,true,true,
         ⟨.single,100000⟩,⟨.single,75000⟩,false⟩⟩
def factoryExample (transfer : Bool) : CarClaim :=
  let a := (evExample true).vehicle
  ⟨true,{a with kind := .newEV ⟨5500000,false,true,true,6000,6000⟩,
                current := ⟨.single,45000⟩, transferredFullAmountToEligibleDealer := transfer}⟩

theorem cliff_at_one_cent :
    usedAmount ⟨2023,2500001,true,true,true⟩ = 0 ∧
    factoryAmount ⟨5500001,false,true,true,6000,6000⟩ = 0 ∧
    factoryAmount ⟨5500000,false,true,true,5999,6000⟩ = 3750 := by decide +kernel

set_option maxRecDepth 100000 in
theorem contract_needs_payment :
    (claimEV (evExample true)).toOption.map (·.owner.netTax) = some 14511 ∧
    (claimEV (evExample false)).toOption.map (·.owner.netTax) = some 18511 := by decide +kernel

end TaxLaw.PersonalCredit
