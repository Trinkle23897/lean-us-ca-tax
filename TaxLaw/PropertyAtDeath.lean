import TaxLaw.AppointmentRights
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

-- Supply the appropriate contribution-date base separately.
-- §2031(c)(2) rounds a shortfall *up* in percentage points.
structure Easement where
  timelyElectedQualifiedDonorLandAndUse : Bool
  domesticIncludingPossessions : Bool
  familyOwnedEntireThreeYears : Bool
  entityAttributionBP : Option Nat
  netUnrestrictedAtContribution : Nat
  easementAtContribution : Nat
  valueInGrossEstate : Nat
  debtRetainedRightsAnd2055f : Nat
  deriving Repr, ToJson, FromJson
def eligibleLand (e : Easement) :=
  e.timelyElectedQualifiedDonorLandAndUse && e.domesticIncludingPossessions &&
   e.familyOwnedEntireThreeYears && e.entityAttributionBP.all (fun b => b ≥ 3000 && b ≤ 10000)
def percentLand (e : Easement) :=
  if eligibleLand e && e.netUnrestrictedAtContribution > 0
  then 40-2*(30-(100*e.easementAtContribution)/e.netUnrestrictedAtContribution) else 0
def landDiscount (e : Easement) :=
  DRD.ratio (percentLand e) 100 (e.valueInGrossEstate-e.debtRetainedRightsAnd2055f)
def maximumU (rows : List Easement) := min 500000 (rows.map landDiscount).sum
def ordinaryProperty : Article "US:2031" :=
  ⟨direct (fun _ : List Nat × List Easement => true)
    (fun (worldIncludedValues,qualifiedPortions) => worldIncludedValues.sum - maximumU qualifiedPortions)⟩
theorem cap_all_parcels (es : List Easement) : maximumU es ≤ 500000 := Nat.min_le_left _ _

-- Candidate already adjusts for mere lapse, marital/charitable
-- contingencies and deductions otherwise recovered by revaluation.
def alternativeDay (death : Date) (firstDeemedDisposition : Option Date) :=
  let last := later death 6
  firstDate last (firstDeemedDisposition.getD last)
structure Valuation where
  gross : Nat
  creditedCh11Cents : Nat
  creditedCh13Cents : Nat
  deriving Repr, DecidableEq, ToJson
def reducedBoth (a b : Valuation) :=
  b.gross < a.gross && b.creditedCh11Cents+b.creditedCh13Cents < a.creditedCh11Cents+a.creditedCh13Cents
def yes2032 (elected : Bool) (due : Date) (submitted : Option Date) (a b : Valuation) :=
  elected && submitted.any (fun f => f.stamp ≤ (later due 12).stamp) && reducedBoth a b
def sixMonth : Article "US:2032" :=
  ⟨direct (fun _ : Bool × Date × Option Date × Valuation × Valuation => true)
     (fun (chose,d,t,v,w) => if yes2032 chose d t v w then w else v)⟩
theorem lower_gross_not_enough (a b : Valuation)
    (h : a.creditedCh11Cents+a.creditedCh13Cents ≤ b.creditedCh11Cents+b.creditedCh13Cents) :
    reducedBoth a b = false := by simp [reducedBoth]; omega

structure Farm where
  usCitizenOrDomiciledElectingWithAgreement : Bool
  designatedUSLandToFamilyInQualifyingUse : Bool
  familyOwnershipUseParticipationMonthsOf96 : Nat
  adjustedGross : Nat
  allRelevantAdjustedBusiness : Nat
  adjustedQualifiedReal : Nat
  grossFMV : Nat
  prescribedUseValue : Nat
  deriving Repr, ToJson, FromJson
def farmEligible (f : Farm) :=
  f.usCitizenOrDomiciledElectingWithAgreement && f.designatedUSLandToFamilyInQualifyingUse &&
    60 ≤ f.familyOwnershipUseParticipationMonthsOf96 && f.familyOwnershipUseParticipationMonthsOf96 ≤ 96 &&
    f.adjustedGross > 0 && 2*f.allRelevantAdjustedBusiness ≥ f.adjustedGross &&
    4*f.adjustedQualifiedReal ≥ f.adjustedGross
def farmReduction (f : Farm) :=
  if farmEligible f then min 1420000 (f.grossFMV-f.prescribedUseValue) else 0
structure LaterFarm where
  inRecapturePeriodBeforeHeirDeath : Bool
  disposalOutsideFamily : Bool
  cessation : Bool
  exception : Bool
  priceArmsLengthOrMarket : Nat
  deriving Repr, ToJson, FromJson
def additionalFarm (e : LaterFarm) (reducedValue taxDifferenceCents : Nat) :=
  if e.inRecapturePeriodBeforeHeirDeath && (e.disposalOutsideFamily || e.cessation) && !e.exception
    then min taxDifferenceCents (100*(e.priceArmsLengthOrMarket-reducedValue)) else 0
def specialUse : Article "US:2032A" :=
  ⟨direct (fun q : Farm × LaterFarm × Nat => farmEligible q.1)
    (fun (q,e,taxDifference) =>
        (farmReduction q,additionalFarm e (q.grossFMV-farmReduction q) taxDifference))⟩
theorem recovery_cap (q : Farm) (e : LaterFarm) (x : Nat) :
    farmReduction q ≤ 1420000 ∧ additionalFarm e (q.grossFMV-farmReduction q) x ≤ x := by
  unfold farmReduction additionalFarm; grind
end TaxLaw.Succession
