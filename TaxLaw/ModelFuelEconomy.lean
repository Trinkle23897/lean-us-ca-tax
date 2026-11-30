import TaxLaw.HeavyHighwayAccount
namespace TaxLaw.RetailTransactionsLaw
open Lean
inductive MotorFuel where
 | gasoline | diesel | petroleumOrNaturalGasProduct (extensionBySecretaryAfterConsultation : Bool)
 | other
 deriving Repr, ToJson, FromJson

def includesFuel : MotorFuel → Bool
 | .other => false
 | .petroleumOrNaturalGasProduct extended => extended
 | _ => true

inductive PublicService where
 | ambulanceOrAmbulanceHearse | governmentLawEnforcement | prescribedEmergency | other
 deriving Repr, DecidableEq, ToJson, FromJson

structure Automobile where
 manufacturerProducerImporterOrLengthenerSale : Bool
 wheels : Nat
 fuel : MotorFuel
 principallyForPublicHighways : Bool
 railOnly : Bool
 ratedUnloadedPounds : Nat
 nonPassengerUnder1978Rules : Bool
 actualUse : PublicService
 soldForThatUse : Bool
 epaModelMpgTenths : Nat
 deriving Repr, ToJson, FromJson

def manufacturedAuto (a : Automobile) :=
 a.manufacturerProducerImporterOrLengthenerSale && a.wheels==4 && includesFuel a.fuel &&
 a.principallyForPublicHighways && !a.railOnly && a.ratedUnloadedPounds≤6000

def excludedAuto (a : Automobile) :=
 a.nonPassengerUnder1978Rules || (a.soldForThatUse && a.actualUse != .other)

def guzzler (a : Automobile) :=
 if manufacturedAuto a && !excludedAuto a then SpecialExcise.gasTable a.epaModelMpgTenths else 0

theorem tax_by_model (a : Automobile) (dollars : Nat) :
 some (guzzler a)=some dollars ↔
    (if a.manufacturerProducerImporterOrLengthenerSale ∧ a.wheels=4 ∧ includesFuel a.fuel ∧
       a.principallyForPublicHighways ∧ ¬ a.railOnly ∧ a.ratedUnloadedPounds≤6000 ∧
       ¬a.nonPassengerUnder1978Rules ∧ (a.soldForThatUse → a.actualUse = .other)
     then dollars=SpecialExcise.gasTable a.epaModelMpgTenths else dollars=0) := by
 simp [guzzler,manufacturedAuto,excludedAuto];grind

def testingNotice (monthsAndTechnicalException : Nat × Bool) :=
 monthsAndTechnicalException.2 || monthsAndTechnicalException.1≥12

theorem advance_procedure (x : Nat × Bool) (valid : Bool) :
 some (testingNotice x)=some valid ↔ (valid ↔ x.1≥12 ∨ x.2) := by
 simp [testingNotice];grind

def automobile (mpg10 : Nat) : Automobile :=
 ⟨true,4,.gasoline,true,false,6000,false,.other,false,mpg10⟩

theorem fuel_thresholds :
 (List.map (fun t => guzzler (automobile t)) [124,125,135,145,155,165,175,185,195,205,215,225]) =
 [7700,6400,5400,4500,3700,3000,2600,2100,1700,1300,1000,0] := by decide +kernel
end TaxLaw.RetailTransactionsLaw
