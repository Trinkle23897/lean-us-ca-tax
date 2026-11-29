import TaxLaw.RiskCompany

namespace TaxLaw.Passive
open Lean

/- Reg. §1.469-5T(a),(e),(f). Minutes excluding investor time
   and work of a nonowner type with avoidance as a principal purpose.
   A limited partner with qualifying general-partner status tests as
   other than limited. Spouse's participation counts even on MFS. -/
structure Work where
  minutes : Nat
  spouse : Nat
  highestOtherIndividual : Nat
  substantiallyAll : Bool
  significantActivityEligible : Bool
  /-- Excluding this activity and activities independently material. -/
  otherSignificantMinutes : Nat
  priorIndependentlyMaterialYears : List Nat
  personalService : Bool
  managementMinutes : Nat
  othersPaidToManageOrManagedLonger : Bool
  factsRegularContinuousSubstantial : Bool
  limitedPartnershipOnly : Bool
  specialFarming2032A : Bool
  deriving Repr, ToJson, FromJson

def combined (w : Work) := w.minutes+w.spouse

def historyThrough (year : Nat) (w : Work) :=
  (w.priorIndependentlyMaterialYears.filter (fun y => y > 0 && y < year)).eraseDups

def eligibleHistory := historyThrough 2025

def commonIn (year : Nat) (w : Work) :=
  let past := historyThrough year w
  combined w > 30000 || (past.filter (fun n => n ≥ year-10)).length ≥ 5 ||
    (w.personalService && past.length ≥ 3)

def commonTests := commonIn 2025

def managementAdjusted (w : Work) :=
  combined w - (if w.othersPaidToManageOrManagedLonger then w.managementMinutes else 0)

def additionalTests (w : Work) :=
  (w.substantiallyAll && combined w > 0) ||
  (combined w > 6000 && combined w ≥ w.highestOtherIndividual) ||
  (w.significantActivityEligible && combined w > 6000 && combined w+w.otherSignificantMinutes > 30000) ||
  (managementAdjusted w > 6000 && w.factsRegularContinuousSubstantial)

def participatesIn (year : Nat) (w : Work) :=
  w.specialFarming2032A || commonIn year w || (!w.limitedPartnershipOnly && additionalTests w)

def participates := participatesIn 2025

theorem restricted_partner (w : Work) (l : w.limitedPartnershipOnly) (other : w.specialFarming2032A = false) :
    participates w = commonTests w := by simp [participates,participatesIn,l,other,commonTests]

def work (n partner : Nat) : Work := ⟨n,partner,50000,false,false,0,[],false,0,false,false,false,false⟩

theorem spouse_minutes :
    participates (work 15000 15000) = false ∧ participates (work 15000 15001) = true := by decide

structure Profession where
  allServiceMinutes : Nat
  nonemployeeMaterialRealty : Nat
  employedInMaterialRealty : Nat
  /-- Highest voting power / value, or capital / profits, including
      attribution as required under §416(i)(1)(B). -/
  eachIncludedEmployerOwnershipBps : Nat
  deriving Repr, ToJson, FromJson

def propertyService (p : Profession) :=
  p.nonemployeeMaterialRealty + (if p.eachIncludedEmployerOwnershipBps > 500 then p.employedInMaterialRealty else 0)

def meets (p : Profession) :=
  propertyService p > 45000 && 2*propertyService p > p.allServiceMinutes

def professional (state joint : Bool) (head spouse : Profession) :=
  !state && (meets head || (joint && meets spouse))

theorem separate_test (h s : Profession) (joint : Bool) :
    professional true joint h s = false ∧
      (professional false true h s = true ↔ meets h = true ∨ meets s = true) := by simp [professional]

theorem strict_hours (x : Profession) :
    (x.eachIncludedEmployerOwnershipBps ≤ 500 → propertyService x = x.nonemployeeMaterialRealty) ∧
    (propertyService x = 45000 ∨ 2*propertyService x = x.allServiceMinutes → meets x = false) := by
  constructor
  · unfold propertyService; grind
  · simp [meets]; omega

/-- Reg. §1.469-1T(e)(3). For multi-class rental use, num/den
    is the average number of days weighted by class-level receipts. -/
structure Use where
  num : Nat
  den : Nat
  significantServices : Bool
  extraordinaryServices : Bool
  holdingForAppreciation : Bool
  otherOwnedTrade : Bool
  primarilyUsedThereNow : Bool
  primarilyUsedInPriorFive : Nat
  rentalGross : Nat
  unadjustedBasis : Nat
  market : Nat
  employerConvenienceHousing : Bool
  customarilyAvailableNonexclusive : Bool
  providedInCapacityAsOwner : Bool
  deriving Repr, ToJson, FromJson

def incidental (p : Use) :=
  p.employerConvenienceHousing ||
    (50*p.rentalGross < min p.unadjustedBasis p.market &&
     (p.holdingForAppreciation ||
       (p.otherOwnedTrade && (p.primarilyUsedThereNow || p.primarilyUsedInPriorFive ≥ 2))))

def rental (p : Use) :=
  p.num > 7*p.den && (p.num > 30*p.den || !p.significantServices) &&
   !p.extraordinaryServices && !incidental p &&
   !p.customarilyAvailableNonexclusive && !p.providedInCapacityAsOwner

theorem short_use (p : Use) :
    (p.num ≤ 7*p.den → rental p = false) ∧
      (p.significantServices = true → p.num ≤ 30*p.den → rental p = false) := by
  simp [rental]; grind

/-- If the rental presumption is removed, material participation
    must STILL be established for this activity (or elected group). -/
def isPassive (rent realty realtyProfessional material : Bool) :=
  (rent && !(realty && realtyProfessional)) || !material

theorem rental_presumption (h s : Profession) (joint material : Bool) :
    isPassive true true (professional true joint h s) material = true ∧
    (isPassive true true (professional false joint h s) material = false ↔
       professional false joint h s = true ∧ material = true) ∧
    isPassive false true (professional true joint h s) material = !material := by
  simp [isPassive,professional]; grind

def active (minimumWithSpouseBps : Nat) (ownerOrSpouseDecisions limitedPartner exceptionByReg : Bool) :=
  1000 ≤ minimumWithSpouseBps && ownerOrSpouseDecisions && (!limitedPartner || exceptionByReg)

def noProfession : Profession := ⟨0,0,0,0⟩
def rent (days : Nat) : Use := ⟨days,1,false,false,false,false,false,0,70000,600000,700000,false,false,false⟩

end TaxLaw.Passive
