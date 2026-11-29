import TaxLaw.DomesticDecedent
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

-- The discharge concerns personal liability, not a discharge
-- of the estate tax, or of other persons liable.
structure Discharge where
  writtenApplicationComplete : Bool
  executor : Bool
  nonresidentEstate : Bool
  applied : Date
  returnFiled : Date
  assessmentEnds : Date
  executorReleased : Option Date
  notifiedAndUndeferredPaid : Bool
  bondWhenRequiredOr6324A : Bool
  giftErrorGoodFaith6103eReliance : Bool
def laterDate (a b : Date) := if a.stamp < b.stamp then b else a
def noticeTime (d : Discharge) :=
  if d.executor then
    some (firstDate d.assessmentEnds (later (laterDate d.applied d.returnFiled) 9))
  else d.executorReleased.map (laterDate (later d.applied 6))
def protection : Article "US:2204" :=
  ⟨direct (fun d : Discharge => d.executor || !d.nonresidentEstate)
    (fun d => (if d.writtenApplicationComplete then noticeTime d else none,
      d.writtenApplicationComplete && d.notifiedAndUndeferredPaid && d.bondWhenRequiredOr6324A,
      d.executor && d.giftErrorGoodFaith6103eReliance))⟩
def equitable : Article "US:2205" :=
  ⟨direct (fun z : Bool × Nat × Bool × Bool => z.1 && z.2.1 > 0)
    (fun (_,paidOnPropertyByOther,undistributed,equitablePayors) =>
        (paidOnPropertyByOther,undistributed,equitablePayors))⟩

structure Reimbursement where
  valueToPerson : Nat
  taxableEstate : Nat
  taxPaidCents : Nat
  contraryDirectionInWill : Bool
  specificWaiverWillOrRevocableTrust : Bool
  toSpouseAndMaritalDeductionHere : Bool
  aggregateMarital : Nat
  toSpouseInsuranceWithDeduction : Nat
  qualifying664Beneficiary : Bool
  deriving Repr, ToJson, FromJson
def proRata (q : Reimbursement) (deduct : Nat) :=
  DRD.ratio (q.valueToPerson-deduct) q.taxableEstate q.taxPaidCents
def byInsurance (q : Reimbursement) :=
  if q.contraryDirectionInWill then 0 else
    proRata q (if q.toSpouseAndMaritalDeductionHere then q.aggregateMarital else 0)
def byPower (q : Reimbursement) :=
  if q.contraryDirectionInWill then 0 else
    proRata q (if q.toSpouseAndMaritalDeductionHere then q.aggregateMarital-q.toSpouseInsuranceWithDeduction else 0)
def byRetained (q : Reimbursement) :=
  if q.specificWaiverWillOrRevocableTrust || q.qualifying664Beneficiary then 0 else proRata q 0
def byLifeMarital (death specificWaiver : Bool) (allPaidCents withoutCents : Nat) :=
  if death && specificWaiver then 0 else allPaidCents-withoutCents
def fromProceeds : Article "US:2206" :=
  ⟨direct (fun t : Bool × Reimbursement => t.1 && t.2.taxableEstate > 0)
     (fun (_,s) => byInsurance s)⟩
def fromPowers : Article "US:2207" :=
  ⟨direct (fun t : Bool × Reimbursement => t.1 && t.2.taxableEstate > 0)
     (fun (_,s) => byPower s)⟩
def fromQtip : Article "US:2207A" :=
  ⟨direct (fun q : Nat × Bool × Nat × Nat => q.1 == 2044 || q.1 == 2519)
     (fun (sec,w,total,without) => byLifeMarital (sec == 2044) w total without)⟩
def fromLife : Article "US:2207B" :=
  ⟨direct (fun t : Bool × Reimbursement => t.1 && t.2.taxableEstate > 0)
     (fun (_,s) => byRetained s)⟩
theorem charity_exception (p : Reimbursement) (h : p.qualifying664Beneficiary) :
    byRetained p = 0 := by simp [byRetained,h]
theorem life_differential (gate : Bool) (total other : Nat) :
    byLifeMarital false gate total other + min other total = total := by
  simp [byLifeMarital]; omega

structure IslandCitizen where
  citizen : Bool
  residentOfPossession : Bool
  citizenshipSolelyThroughPossession : Bool
  deriving Repr, ToJson, FromJson
def eligiblePossession (c : IslandCitizen) := c.citizen && c.residentOfPossession
def usDecedent : Article "US:2208" := ⟨direct eligiblePossession (fun x => !x.citizenshipSolelyThroughPossession)⟩
def foreignDecedent : Article "US:2209" := ⟨direct eligiblePossession IslandCitizen.citizenshipSolelyThroughPossession⟩
end TaxLaw.Succession
