import TaxLaw.NonTaxDebtCollection
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
inductive VehicleDebtOrigin where
  | registration | transfer | license | useTax
  | standingOrParking (violationNoticeServedOnOwner : Bool)
  | tollOr40252Penalty
  | courtFineOrAssessment (departmentCollects : Bool)
  | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure VehicleCharge where
  kind : VehicleDebtOrigin
  overdue : Bool
  principalCents : Nat
  interestPenaltiesAndRelatedFeesCents : Nat
  deriving Repr, ToJson, FromJson
def chargeIndex : VehicleDebtOrigin → Nat
  | .registration => 1 | .transfer => 2 | .license => 3 | .useTax => 4 | .standingOrParking true => 5
  | .tollOr40252Penalty => 6 | .courtFineOrAssessment true => 7 | _ => 0
def vehicleDebtIndexSum (items : List VehicleCharge) (index : Option Nat) :=
  (items.map fun i =>
    let k := chargeIndex i.kind
    if i.overdue && k > 0 && index.all (· == k) then i.principalCents+i.interestPenaltiesAndRelatedFeesCents else 0).sum
structure ReferredVehicles where
  day : Date
  debts : List VehicleCharge
  levy : Option ReferredLevy
  ftbIssuedProgramInstrument : Bool
  ftbItselfApproved : Bool
  proposedContractNecessary : Bool
  proposedPrivateCollectionAgency : Bool
  delegateCollectionToDMV : Bool
  agreedFundOrAccount : Option String
  deriving Repr, ToJson, FromJson
def allowedVehicleContract (x : ReferredVehicles) :=
  x.proposedContractNecessary && !x.proposedPrivateCollectionAgency
def referredVehicleRows (src : String) (x : ReferredVehicles) : Plan Effect :=
  let effective := x.day.valid && x.day.stamp ≥ 20210923
  let overdue := vehicleDebtIndexSum x.debts none
  let batch := effective && overdue > 0
  let item := fun (i : Nat) (label : String) =>
    let due := vehicleDebtIndexSum x.debts (some i)
    directRow (effective && due > 0) label ++ [clause (effective && due > 0) False (.cents due)]
  let program := effective && x.ftbIssuedProgramInstrument
  let schedule := [
    directRow batch "Transfer collection of these delinquencies, interest, penalties and related fees from DMV to FTB." ++
      [clause batch False (.cents overdue)],
    item 1 "Registration fees.",item 2 "Transfer fees.",item 3 "License fees.",item 4 "Use taxes.",
    item 5 "Noticed standing or parking violations.",item 6 "Unpaid tolls or toll evasion penalties.",
    item 7 "Court fine or penalty assessment within DMV's collection authority.",
    directRow batch "Read department references about this duty as FTB.",
    directRow batch "Collect as a final Part 10 tax, including earnings withholding. Apply consistent and relevant laws, including Parts 10, 10.2 and 10.7."]
  ⟨src,schedule ++ referredLevyRows batch overdue x.levy ++ [
    directRow batch "FTB deposits by agreement with DMV. DMV distributes under the statutes governing its own receipts." ++
      [clause (batch && x.agreedFundOrAccount.isSome) False (.instruction (x.agreedFundOrAccount.getD ""))],
    directRow batch "Use section 19376 tax collection or former department mechanisms.",
    directRow program "Expedite implementation outside the Administrative Procedure Act chapter.",
    directRow program "The Franchise Tax Board itself must approve the excluded instrument." ++
      [clause (program && !x.ftbItselfApproved) False (.review "Board approval outstanding.")],
    directRow (effective && allowedVehicleContract x) "FTB may contract, including a percentage of resulting revenues." ++
      directRow (effective && x.proposedPrivateCollectionAgency) "Private collection agency contracting under section 19377 is barred." ++
      directRow (effective && x.delegateCollectionToDMV) "FTB may delegate collection to DMV.",
    directRow effective "Apply the amendments from their effective date."]⟩
def vehicleReferralCase : ReferredVehicles :=
  ⟨⟨2025,8,1⟩,[⟨.registration,true,10000,700⟩,⟨.standingOrParking false,true,15000,500⟩,
    ⟨.standingOrParking true,true,9500,100⟩],some referredLevyExample,true,true,true,true,true,none⟩
theorem debt_and_contract_exclusions :
    let x := vehicleReferralCase
    vehicleDebtIndexSum x.debts (some 5) = 9600 ∧ vehicleDebtIndexSum x.debts none = 20300 ∧
    !allowedVehicleContract x ∧ allowedVehicleContract {x with proposedPrivateCollectionAgency := false} := by decide +kernel
end TaxLaw.StateProcedureLaw
