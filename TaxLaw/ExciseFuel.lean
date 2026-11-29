import TaxLaw.DatedPayments
namespace TaxLaw.SpecialExcise
open SourceReading Procedure Merchants Lean
inductive Product where
  | ordinaryGas | aviationGas | diesel | dieselQualifiedEmulsion | kerosene
  | airKeroseneRegisteredCommercial | airKeroseneOther | notTaxableFuel
  deriving Repr,DecidableEq,ToJson,FromJson
def baseMills : Product → Nat
  | .ordinaryGas => 183
  | .aviationGas => 193
  | .diesel | .kerosene => 243
  | .dieselQualifiedEmulsion => 197
  | .airKeroseneRegisteredCommercial => 43
  | .airKeroseneOther => 218
  | .notTaxableFuel => 0
def liquid : Article "US:4083" :=
  ⟨onFacts (fun x : Product => x != .notTaxableFuel)⟩
structure Blended where
  day : Date
  product : Product
  taxableEventButForStatedExemption : Bool
  gallons : Nat
  all4082aTestsMet : Bool
  exemptExportOrVesselDetermination : Bool
  eligibleKeroseneAirUse4082e : Bool
  airForeignOrPossessionTrade : Bool
  deriving Repr,ToJson,FromJson
def dyed (q : Blended) :=
  [.diesel,.kerosene,.dieselQualifiedEmulsion].contains q.product && q.all4082aTestsMet
def amountPerGallon (q : Blended) : Nat × Nat :=
  let active := q.taxableEventButForStatedExemption && q.product != .notTaxableFuel
  let air := q.eligibleKeroseneAirUse4082e
  (if !active || dyed q || air then 0 else baseMills q.product,
   if !active || (dyed q && q.exemptExportOrVesselDetermination) || (air && q.airForeignOrPossessionTrade) then 0 else 1)
def levyFuel : Article "US:4081" :=
  ⟨direct (fun q : Blended => q.day.valid2025)
    (fun q => ((amountPerGallon q).1*q.gallons,(amountPerGallon q).2*q.gallons))⟩
def exemptionDiesel : Article "US:4082" :=
  ⟨direct (fun q : Blended => q.day.valid2025) amountPerGallon⟩
def buyerFuel : Article "US:4084" := ⟨Remedy.references ["6420","6421","6427"]⟩
def exchange : Article "US:4105" :=
  ⟨direct (fun q : Bool × Bool × Bool × Bool × Bool => q.1 && q.2.1 && q.2.2.1 && q.2.2.2.1 && q.2.2.2.2)
      (fun (_nonSaleBothRegistered,_inventoryHolder,_beforeOrAtRemoval,_operatorRecordsReceiver,_written) =>
        "Deliverer not liable under §4081(a)(1)(A)(ii).")⟩
def registration : Article "US:4101" :=
  ⟨direct (fun withinMandatoryCategories : Bool => withinMandatoryCategories)
     (fun _ => "Registration required.")⟩
def books : Article "US:4102" :=
  ⟨direct (fun recordsRequired : Bool => recordsRequired)
     (fun _ => "Open to inspection under prescribed regulations.")⟩
def personalDuty : Article "US:4103" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && (q.2.1 || q.2.2))
     (fun (_willfulDefaultCovered,_dutyAndWillfulFailure,_willfullyCaused) => "Joint and several.")⟩
def benefitReturn : Article "US:4104" :=
  ⟨onFacts (fun s : String =>
    (["34","40","40A"].contains s,["4041(b)(2)","6426","6427(e)"].contains s))⟩
def dieselTruck : Article "US:4041" :=
  ⟨direct (fun q : Bool × Bool × Bool × Nat => q.1 && !q.2.1 && !q.2.2.1)
    (fun (_coveredOrdinaryHighwayDieselSaleOrUse,_useFollowingTaxableSale,_uncredited4081MainTax,gallons) =>
      243*gallons)⟩
def inland : Article "US:4042" :=
  ⟨direct (fun q : Bool × Bool × Bool × Bool × Nat => q.1 && !q.2.1 && !q.2.2.1 && !q.2.2.2.1)
    (fun (_designatedWaterwayCommerce,_highSeasDraftOver12Feet,_mainlyPassengers,_specifiedBargeMovement,gallons) =>
      291*gallons)⟩
def fractional : Article "US:4043" :=
  ⟨direct (fun q : Date × Bool × Nat => q.1.stamp≤(⟨2028,9,30⟩:Date).stamp && q.2.1)
    (fun (_useDate,_qualifyingOwnerTransportOrOnAccountIncludingDeadhead,gallons) => 141*gallons)⟩
def removedStart := California.Statute.plusDays 180 (⟨2025,7,4⟩ : Date)
def eligible6435 (q : Blended) := dyed q && removedStart.stamp≤q.day.stamp
def recoverTankTax (q : Blended) (other4041d5 : Bool) :=
  eligible6435 q || (dyed q && q.exemptExportOrVesselDetermination) ||
    (q.eligibleKeroseneAirUse4082e && q.airForeignOrPossessionTrade) || other4041d5
structure FuelRecovery where
  batch : Blended
  priorTaxIncludingTankMills : Nat
  actuallyRemovedByClaimant : Bool
  claimantPaidThisPriorTaxToIRS : Bool
  sameFuelPriorTaxNeverCreditedOrRefunded : Bool
  registrationReturnEvidenceAndPeriodEstablished : Bool
  deriving Repr,ToJson,FromJson
def eligibleClaim (x : FuelRecovery) :=
  x.actuallyRemovedByClaimant && x.claimantPaidThisPriorTaxToIRS &&
  x.sameFuelPriorTaxNeverCreditedOrRefunded && x.priorTaxIncludingTankMills>0 && eligible6435 x.batch
def dieselPrior : Article "US:6435" :=
  ⟨direct (fun x => x.registrationReturnEvidenceAndPeriodEstablished && eligibleClaim x)
      (fun x => (x.priorTaxIncludingTankMills,"No interest."))⟩
def tankRefund : Article "US:6430" :=
  ⟨onFacts (fun q : Blended × Bool => recoverTankTax q.1 q.2)⟩
theorem last_day : removedStart = ⟨2025,12,31⟩ := by decide +kernel
theorem same_payer (x : FuelRecovery) (n : !x.claimantPaidThisPriorTaxToIRS) :
     eligibleClaim x = false := by simp at n; simp [eligibleClaim,n]
structure FuelBalance where
  currentMainMills : Nat
  currentTankMills : Nat
  priorRecoverableHereMills : Nat
  interest : Nat
  deriving Repr,DecidableEq,ToJson
def priorFuel (x : FuelRecovery) : Except String FuelBalance := do
  let q := x.batch
  if !q.day.valid2025 || ![.diesel,.kerosene].contains q.product || q.gallons==0 ||
    q.eligibleKeroseneAirUse4082e || !x.registrationReturnEvidenceAndPeriodEstablished then
      throw "Use a verified 2025 non-aviation terminal batch and §48.6435-1T claim facts."
  let (main,tank) := amountPerGallon q
  return ⟨main*q.gallons,tank*q.gallons,if eligibleClaim x then x.priorTaxIncludingTankMills else 0,0⟩
def priorLot (d : Nat) (payer credited : Bool) : FuelRecovery :=
  ⟨⟨⟨2025,12,d⟩,.diesel,true,10000,true,false,false,false⟩,2440000,true,payer,!credited,true⟩
end TaxLaw.SpecialExcise
