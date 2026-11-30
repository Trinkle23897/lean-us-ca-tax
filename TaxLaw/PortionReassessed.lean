import TaxLaw.Title
import TaxLaw.LocalRollAndCalendar
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
-- One parcel with constant whole-market value and normal annual lien
-- dates. Amounts in cents. Include every qualifying transfer in the
-- assessment year, not just the last deed.
structure Deeds where
  fiscalStartYear : Nat
  yearCompleteAndConstantWholeValue : Bool
  changedInterest : Bool
  joint62f : Bool
  wholeCents : Nat
  transfers : List (LienTime × Nat)
  unitWithCommonAppurtenances : Bool
  deriving Repr, ToJson, FromJson

def deedValues (q : Deeds) : List Nat :=
  let start := annualLien q.fiscalStartYear
  let stop := annualLien (q.fiscalStartYear+1)
  ((q.transfers.filter fun t => inYear start stop t.1).map Prod.snd)

def minorShare (whole total : Nat) :=
  total < 1000000 && 20*total < whole

theorem same_dollar_threshold (whole : Nat) (parts : List Nat) :
    minorShare (100*whole) (100*parts.sum) = Title.trivialPart whole parts := by
  unfold minorShare Title.trivialPart
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

inductive PortionRule where
  | outside
  | negligible (cumulatedCents : Nat)
  | onlyTransferred (cumulatedCents : Nat)
  | unitAndAttachedCommonShareChargeOnlyThatUnit (cumulatedCents : Nat)
  deriving Repr, ToJson, DecidableEq

def yearOfDeeds (k : String) (q : Deeds) : Option (Resolution PortionRule) := do
  guard (k=="65.1" && q.fiscalStartYear≥1997 && q.yearCompleteAndConstantWholeValue)
  guard (q.wholeCents>0 && q.transfers.all (fun t => t.1.valid && t.2≤q.wholeCents))
  let values := deedValues q
  let amount := values.sum
  let changed := q.changedInterest && !q.joint62f && !values.isEmpty
  let normal := if q.unitWithCommonAppurtenances then
    PortionRule.unitAndAttachedCommonShareChargeOnlyThatUnit amount
    else .onlyTransferred amount
  return ⟨changed,minorShare q.wholeCents amount,.outside,normal,.negligible amount⟩

def twoDeeds (second whole : Nat) : Deeds :=
  ⟨2025,true,true,false,whole,
    [(⟨⟨2025,12,28⟩,800⟩,500000),(⟨⟨2026,1,1⟩,0⟩,second),
     (⟨⟨2026,1,1⟩,1⟩,700000)],false⟩

theorem strict_two_thresholds :
   resolve (yearOfDeeds "65.1") (twoDeeds 499999 30000000)=some (.negligible 999999) ∧
   resolve (yearOfDeeds "65.1") (twoDeeds 500000 30000000)=some (.onlyTransferred 1000000) ∧
   resolve (yearOfDeeds "65.1") (twoDeeds 400000 18000000)=some (.onlyTransferred 900000) :=
   by decide +kernel

theorem same_market_halves (each : Nat) : minorShare (2*each) each = false := by
  unfold minorShare; simp; omega

inductive Succession where
 | byWillOrTrust | intestacy | operationOfLaw | another
 deriving Repr, ToJson, FromJson, DecidableEq

structure Coresidents where
  death : Date
  recordedCotenancySince : Date
  continuousJointUseSince : Date
  succession : Succession
  onlyTwoIndividualsJointOrInCommonEntirety : Bool
  survivorTakesWholeImmediatelyAtDeath : Bool
  principalHomeOfBothEligibleForEitherExemptionImmediatelyBefore : Bool
  signedAffidavitUnderPenaltyOfPerjury : Bool
  otherExclusion : Bool
  deriving Repr, ToJson, FromJson

def oneYearBefore (d : Date) : Date := ⟨d.year-1,d.month,d.day⟩

def coownedYear (q : Coresidents) :=
  let prior := oneYearBefore q.death
  q.recordedCotenancySince.stamp ≤ prior.stamp && q.continuousJointUseSince.stamp ≤ prior.stamp

def deathTest (q : Coresidents) : Title.Cotenancy :=
  ⟨q.death,q.onlyTwoIndividualsJointOrInCommonEntirety,
   q.survivorTakesWholeImmediatelyAtDeath && q.succession  !=  .another,coownedYear q,
   q.principalHomeOfBothEligibleForEitherExemptionImmediatelyBefore,
   q.signedAffidavitUnderPenaltyOfPerjury,q.otherExclusion⟩

inductive CotenantOrder where
  | useOtherExclusion | excludeThisTransfer | noExclusionUnder62point3
  deriving Repr, ToJson, DecidableEq

def survivingOwner (k : String) (q : Coresidents) : Option (Resolution CotenantOrder) := do
  guard (k=="62.3" && q.death.valid && (oneYearBefore q.death).valid)
  guard (q.recordedCotenancySince.valid && q.continuousJointUseSince.valid &&
     q.recordedCotenancySince.stamp≤q.death.stamp && q.continuousJointUseSince.stamp≤q.death.stamp)
  return ⟨q.otherExclusion || Title.deathExclusion (deathTest q),q.otherExclusion,
            .noExclusionUnder62point3,.excludeThisTransfer,.useOtherExclusion⟩

def oneSurvivor (signed : Bool) : Coresidents :=
  ⟨⟨2023,6,30⟩,⟨2022,6,30⟩,⟨2022,6,30⟩,.byWillOrTrust,true,true,true,signed,false⟩

theorem affidavit_matters :
   resolve (survivingOwner "62.3") (oneSurvivor true)=some .excludeThisTransfer ∧
   resolve (survivingOwner "62.3") (oneSurvivor false)=some .noExclusionUnder62point3 ∧
   resolve (survivingOwner "62.3") {(oneSurvivor true) with continuousJointUseSince:=⟨2022,7,1⟩}=
       some .noExclusionUnder62point3 := by decide +kernel

theorem limited_reassessment (k : String) (x : Deeds) (v : PortionRule) :
    resolve (yearOfDeeds k) x=some v ↔ permits (yearOfDeeds k) x v :=
  prescribed_effect (yearOfDeeds k) x v

theorem death_of_cotenant (k : String) (x : Coresidents) (v : CotenantOrder) :
    resolve (survivingOwner k) x=some v ↔ permits (survivingOwner k) x v :=
  prescribed_effect (survivingOwner k) x v
end TaxLaw.RealEstateLaw
