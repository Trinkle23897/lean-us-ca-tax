import TaxLaw.AlcoholAccounts
namespace TaxLaw.DrinkTaxes
open SourceReading Procedure Merchants Lean
inductive Damage where
  | coveredDisaster | maliciousDamageNotTheft | other
  deriving Repr,DecidableEq,ToJson,FromJson
structure DamageClaim where
  tobaccoOrPapersOrTubesInsteadOfBeverage : Bool
  puertoRicoManufacturedDrink : Bool
  removedAndHeldForSaleByClaimant : Bool
  locationAndProofVerified : Bool
  insuredOrIndemnifiedForTax : Bool
  cause : Damage
  officiallyCondemnedOrUnmarketableNotLost : Bool
  alreadyDestroyedWithAcceptedSupervision : Bool
  taxPaidOrDeterminedAndDutyPaidCents : Nat
  lostUnmarketableOrCondemned : Date
  relatedStaffordDeclaration : Option Date
  filed : Date
  nominalDatesAndLegalStatusConfirmed : Bool
  deriving Repr,ToJson,FromJson
def disaster (x : DamageClaim) := x.cause==.coveredDisaster && x.relatedStaffordDeclaration.isSome
def expiry (x : DamageClaim) :=
 let primary := months x.lostUnmarketableOrCondemned 6
 let alternative := (x.relatedStaffordDeclaration.map (fun d => months d 6)).getD primary
 if disaster x && (x.tobaccoOrPapersOrTubesInsteadOfBeverage || alternative.stamp>primary.stamp)
 then alternative else primary
def underAct (x : DamageClaim) :=
 if x.tobaccoOrPapersOrTubesInsteadOfBeverage then disaster x
 else !x.puertoRicoManufacturedDrink && x.cause != Damage.other
def claimable (x : DamageClaim) :=
 x.removedAndHeldForSaleByClaimant && x.locationAndProofVerified && !x.insuredOrIndemnifiedForTax &&
    underAct x && (disaster x || x.taxPaidOrDeterminedAndDutyPaidCents≥25000) &&
    x.filed.stamp≤(expiry x).stamp
def toDestroy (x : DamageClaim) :=
    x.officiallyCondemnedOrUnmarketableNotLost && !x.alreadyDestroyedWithAcceptedSupervision
structure ReliefClaim where
  specialMajorDisaster : Bool
  nominalDeadline : Option Date
  sectionEligible : Bool
  noInterestCents : Nat
  supervisedDestructionBeforePayment : Bool
  supervisedDestructionAfterPayment : Bool
  deriving Repr,ToJson,DecidableEq
def payClaim (x : DamageClaim) : ReliefClaim :=
 let mark := x.tobaccoOrPapersOrTubesInsteadOfBeverage
 let ok := claimable x
 let todo := ok && toDestroy x
 ⟨disaster x,if underAct x then some (expiry x) else none, ok, if ok then x.taxPaidOrDeterminedAndDutyPaidCents else 0,
     todo && mark,todo && !mark⟩
theorem no_double_recovery (x : DamageClaim) (i : x.insuredOrIndemnifiedForTax) :
 (payClaim x).noInterestCents=0 := by simp [payClaim,claimable,i]
theorem disaster_needed (x : DamageClaim) (q : claimable x) (h : !disaster x) :
   !x.tobaccoOrPapersOrTubesInsteadOfBeverage ∧ x.taxPaidOrDeterminedAndDutyPaidCents≥25000 := by
 simp [claimable,underAct] at q; grind
theorem no_conflicting_times (x : DamageClaim) :
 ¬((payClaim x).supervisedDestructionAfterPayment && (payClaim x).supervisedDestructionBeforePayment) := by
 simp [payClaim]; grind
def beverageClaim : Article "US:5064" :=
 ⟨direct (fun x : DamageClaim => !x.tobaccoOrPapersOrTubesInsteadOfBeverage) payClaim⟩
def tobaccoClaim : Article "US:5708" :=
 ⟨direct DamageClaim.tobaccoOrPapersOrTubesInsteadOfBeverage payClaim⟩
def lossSupport (x : DamageClaim) : Except String ReliefClaim :=
 if !x.nominalDatesAndLegalStatusConfirmed || !x.lostUnmarketableOrCondemned.valid2025 ||
    !x.filed.valid || x.filed.stamp<x.lostUnmarketableOrCondemned.stamp ||
    x.relatedStaffordDeclaration.any (fun d => !d.valid || d.stamp>x.filed.stamp)
 then .error "Establish one event, affected goods, proof, indemnity, cause, filing dates and any extension first."
 else .ok (payClaim x)
def floods (tobacco declared : Bool) (claim : Nat) : DamageClaim :=
  ⟨tobacco,false,true,true,false,.coveredDisaster,true,false,claim,⟨2025,3,3⟩,
      if declared then some ⟨2025,3,20⟩ else none,⟨2025,9,2⟩,true⟩
end TaxLaw.DrinkTaxes
