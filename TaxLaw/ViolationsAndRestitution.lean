import TaxLaw.RevenueOffense
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open TraderRights Procedure Merchants
deriving instance Repr, ToJson, FromJson for FalseReport,Suppression,MissingPermit,Restitution

inductive SalesViolation where
 | returning (x : FalseReport)
 | other (offense differentSanctionApplies : Bool)
 | deliberate (statutoryIntentViolation : Bool) (consecutiveMonthsUnreportedCents : List Nat)
 | device (x : Suppression)
 | prosecution (act found filed : Date)
 | seller (x : MissingPermit)
 | restitution (x : Restitution)
 | earlierCase (past period : Date) (otherRequirementsEstablished : Bool)
 deriving Repr, ToJson, FromJson

inductive Sanction where
 | noneHere
 | misdemeanorFineOrCountyJailOrBoth (minDollars maxDollars months : Nat)
 | felonyFineOrCustodyOrBoth (minDollars maxDollars : Nat) (months : List Nat)
 | separateStatutoryOffenses (misdemeanor : Bool) (commercialFineLimitDollars : Option Nat)
     (alternativeCustodyMonths : List Nat) (resultingTaxPenaltyInterest : Nat) (otherProsecutionPreserved : Bool)
 | withinLimit (lastDay : Date) (met : Bool)
 | additionalPenalty (cents : Nat)
 | collectibleWithoutChapterSixLimitOrRefund (finalAsRestitutionOn : Option Date)
     (interestFrom : Date) (interestBP unpaidSecuredByRecordableLien : Nat)
 | precluded (met : Bool)
 deriving Repr, ToJson, DecidableEq

def missingPermitBase (p : MissingPermit) :=
 p.taxDueWithout-p.vehicleVesselAircraftAlreadySubject6485_1Or6514_1

def punish (k : String) : ProcedureRule SalesViolation Sanction
 | .returning r => do
   guard (k=="7152")
   let violation := (r.required && r.falseOrFraudulentWithIntent) ||
     r.willfullyAssistedMaterialFalseOrFraudulentDocument
   return .onlyWhen violation .noneHere (.misdemeanorFineOrCountyJailOrBoth 1000 5000 12)
 | .other violation special => do
   guard (k=="7153")
   return ⟨violation,special,.noneHere,.misdemeanorFineOrCountyJailOrBoth 1000 5000 12,.noneHere⟩
 | .deliberate violation monthsInOrder => do
   guard (k=="7153.5")
   return .onlyWhen (felony violation monthsInOrder) .noneHere
     (.felonyFineOrCustodyOrBoth 5000 20000 [16,24,36])
 | .device x => do
   guard (k=="7153.6")
   let commercial := x.listedCommercialActKnowingSolePurpose && !x.corporatePossessionOnlyToCombatAbuse
   let ceiling := if commercial then some (if x.numberUnderB2≤3 then 5000 else 10000) else none
   return .onlyWhen x.statutoryItemInState .noneHere
     (.separateStatutoryOffenses x.purchaseInstallOrUseWithIntent ceiling
       (if commercial then [12,16,24,36] else [])
       (if x.actuallyUsed then x.resultingTaxesPenaltiesInterest else 0) true)
 | .prosecution act found filed => do
   guard (k=="7154" && [act,found,filed].all (·.valid) && act.stamp≤found.stamp && act.stamp≤filed.stamp)
   let last := later (months act 60) (some (months found 24))
   return .onlyWhen true .noneHere (.withinLimit last (filed.stamp≤last.stamp))
 | .seller q => do
   guard (k=="7155" && q.monthsInCAAsSellerWithout>0 &&
     q.vehicleVesselAircraftAlreadySubject6485_1Or6514_1≤q.taxDueWithout)
   let small := q.totalMeasureCents≤100000*q.monthsInCAAsSellerWithout
   return ⟨q.knowingEvasiveFailureByFirstReturnDue,small,.noneHere,
     .additionalPenalty (nearest (missingPermitBase q) 50),.noneHere⟩
 | .restitution q => do
   guard (k=="7157" && q.actionDay.valid && q.appearsInRecords.valid &&
     q.appearsInRecords.stamp≤q.actionDay.stamp)
   let balance := q.courtCriminalAmountsDueToBoard+q.accrued-q.satisfied
   return .onlyWhen (q.actionDay.year≥2012) .noneHere
     (.collectibleWithoutChapterSixLimitOrRefund
       (if q.restitutionOrder then some q.appearsInRecords else none)
       q.appearsInRecords (max q.otherwiseApplicableBP q.adjustedBP) balance)
 | .earlierCase a b sufficient => do
   guard (k=="7176" && a.valid && b.valid)
   return .onlyWhen (quarterEnd a == quarterEnd b && sufficient) (.precluded false) (.precluded true)

theorem disregard_filer_consent (x : FalseReport) (consent : Bool) :
  resolve (punish "7152") (.returning {x with filerKnewOrConsented:=consent}) =
  resolve (punish "7152") (.returning x) := rfl

theorem rolling_window_iff (yes : Bool) (xs : List Nat) :
  resolve (punish "7153.5") (.deliberate yes xs)=
    some (.felonyFineOrCustodyOrBoth 5000 20000 [16,24,36]) ↔
      yes ∧ ∃ i < xs.length, 2500000 ≤ ((xs.drop i).take 12).sum := by
  rw [← rolling_proof]
  cases e : felony yes xs <;> simp [resolve,punish,guard,Resolution.onlyWhen,Resolution.result,e]

theorem cannot_charge_vehicle_portion_twice (q : MissingPermit)
   (h : q.vehicleVesselAircraftAlreadySubject6485_1Or6514_1≤q.taxDueWithout) :
   missingPermitBase q+q.vehicleVesselAircraftAlreadySubject6485_1Or6514_1=q.taxDueWithout := by
  unfold missingPermitBase; omega

theorem quarterly_tax_litigation :
  resolve (punish "7176") (.earlierCase ⟨2025,8,1⟩ ⟨2025,9,30⟩ true)=some (.precluded true) ∧
  resolve (punish "7176") (.earlierCase ⟨2025,8,1⟩ ⟨2025,10,1⟩ true)=some (.precluded false) :=
  by decide +kernel

theorem court_effects (k : String) (x : SalesViolation) (v : Sanction) :
    resolve (punish k) x=some v ↔ permits (punish k) x v :=
  prescribed_effect (punish k) x v
end TaxLaw.ReturnsAndCollectionLaw
