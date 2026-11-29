import TaxLaw.InterstateBoard
namespace TaxLaw.Shops
open Lean SourceReading
inductive Provider where
  | eyeDoctor | dispensingOptician | pharmacist | veterinarian | chiropractor | podiatrist
  | hearingDispenser | xrayProducer | transportDepartment
  deriving DecidableEq
inductive Supply where
  | ophthalmic | replacementContacts4124 | statutoryAnimalDrug | animalFoodOrVitamins
  | vitaminMineralSupplementOrOrthotic | footProsthesisOrInlay | hearingAid
  | filmForHumanDiagnosisNotCosmetic | vehicleLeasebackForPassengerTransport | other
  deriving DecidableEq
structure Encounter where
  licensedAndInRequiredServicesOrTransaction : Bool
  provider : Provider
  furnished : Supply
def consumerOnly {α : Type} (covered : α → Bool) :=
  direct covered (fun _ => "consumer for covered items, not retailer")
def role (ps : List (Provider × Supply)) :=
  consumerOnly (fun p : Encounter =>
    p.licensedAndInRequiredServicesOrTransaction && ps.contains (p.provider,p.furnished))
def lenses : Article "CA:6018" :=
  ⟨role [(.eyeDoctor,.ophthalmic),(.dispensingOptician,.ophthalmic),
     (.eyeDoctor,.replacementContacts4124),(.dispensingOptician,.replacementContacts4124),
     (.pharmacist,.replacementContacts4124)]⟩
def animalMedicine : Article "CA:6018.1" := ⟨role [(.veterinarian,.statutoryAnimalDrug)]⟩
def chiropractic : Article "CA:6018.4" := ⟨role [(.chiropractor,.vitaminMineralSupplementOrOrthotic)]⟩
def inlays : Article "CA:6018.5" := ⟨role [(.podiatrist,.footProsthesisOrInlay)]⟩
def hearing : Article "CA:6018.7" := ⟨role [(.hearingDispenser,.hearingAid)]⟩
def transitFleet : Article "CA:6018.8" := ⟨role [(.transportDepartment,.vehicleLeasebackForPassengerTransport)]⟩
def diagnosticFilm : Article "CA:6020" :=
  ⟨role [(.xrayProducer,.filmForHumanDiagnosisNotCosmetic)]⟩

structure Clean where
  eligiblePickupPressingOrPlant : Bool
  priorAlterationCharges : Nat
  priorTotal : Nat
  cleaningDyeingCharges : Nat
  total : Nat
  alteringNewOrUsedGarment : Bool
def cleaning (t : Clean) :=
  t.eligiblePickupPressingOrPlant && t.alteringNewOrUsedGarment && t.priorTotal > 0 && t.total > 0 &&
    5*t.priorAlterationCharges ≤ t.priorTotal && 4*t.cleaningDyeingCharges ≥ 3*t.total
def dyeing : Article "CA:6018.6" := ⟨consumerOnly cleaning⟩
structure Rescue where
  year : Nat
  recognizedSupportedExemptService : Bool
  paysAnyRegularSalary : Bool
  profitsSolelyForPurpose : Bool
  priorDollars : Nat
  secondPriorDollars : Nat
  deriving Lean.ToJson, Lean.FromJson, Repr
def volunteer (t : Rescue) :=
  t.year < 2031 && t.recognizedSupportedExemptService && !t.paysAnyRegularSalary &&
   t.profitsSolelyForPurpose && (t.priorDollars < 100000 || t.secondPriorDollars < 100000)
def department : Article "CA:6018.10" := ⟨consumerOnly volunteer⟩
theorem two_high_years (u : Rescue) (a : u.priorDollars ≥ 100000) (b : u.secondPriorDollars ≥ 100000) :
    volunteer u = false := by unfold volunteer; grind

structure Veteran where
  coveredUnreimbursedPayment : Date
  writtenClaim : Date
  licensedItinerant6018_3FullyPaidClaimProved : Bool
  taxPenaltyInterestCents : Nat
  alreadyReceivedCents : Nat
  allClaimsCents : Nat
def eligibleOld (q : Veteran) :=
  q.licensedItinerant6018_3FullyPaidClaimProved &&
  q.coveredUnreimbursedPayment.valid && q.writtenClaim.valid &&
  20020401 ≤ q.coveredUnreimbursedPayment.stamp && q.coveredUnreimbursedPayment.stamp < 20100401 &&
  q.writtenClaim.year == 2015 &&
  q.allClaimsCents ≥ q.taxPenaltyInterestCents-q.alreadyReceivedCents
def award (x : Veteran) :=
  let share := x.taxPenaltyInterestCents-x.alreadyReceivedCents
  if x.allClaimsCents ≤ 5000000 then share else share*5000000/x.allClaimsCents
def vendorRepayment : Article "CA:6018.2" :=
  ⟨direct eligibleOld (fun x => (award x,0,"certify by March 1, 2016; revert unused balance"))⟩
theorem historical_vendor (q : Veteran) (now : q.writtenClaim.year = 2025) :
    eligibleOld q = false := by simp [eligibleOld,now]
end TaxLaw.Shops
