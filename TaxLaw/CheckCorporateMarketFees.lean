import TaxLaw.CheckCorporateChange
import TaxLaw.CheckCorporateVehicleStatus

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

inductive Kin267 where
  | siblingFullOrHalf | spouse | ancestorOrLinealDescendant | other
  deriving Repr, ToJson, FromJson, DecidableEq

/-- State indirect holdings after the attribution mandated by IRC
    §267(c) and applicable regulations. Supply every relationship. -/
inductive Pair267 where
  | family (kin : Kin267)
  | individualAndCorporation (stakeByValue : Share)
  | corporationsInSameControlledGroup267f
  | grantorAndFiduciary
  | fiduciariesOfSeparateTrustsWithCommonGrantor
  | fiduciaryAndBeneficiaryOfSameTrust
  | fiduciaryAndBeneficiaryOfSeparateTrustsWithCommonGrantor
  | fiduciaryAndCorporation (stakeOfTrustOrGrantor : Share)
  | controllerOrIndividualWhoseFamilyControls501Organization
  | corporationAndPartnership (sameOwnersStock capital profits : Share)
  | sAndAnotherSOrC (sameOwnersFirstStock secondStock : Share)
  | executorAndBeneficiaryOfSameEstate (inSatisfactionOfPecuniaryBequest : Bool)
  deriving Repr, ToJson, FromJson

def Pair267.shares : Pair267 → List Share
  | .individualAndCorporation s | .fiduciaryAndCorporation s => [s]
  | .corporationAndPartnership a b c => [a,b,c]
  | .sAndAnotherSOrC a b => [a,b]
  | _ => []

def Pair267.included : Pair267 → Bool
  | .family k => k != .other
  | .individualAndCorporation s | .fiduciaryAndCorporation s => s.moreThanHalf
  | .corporationAndPartnership a b c => a.moreThanHalf && (b.moreThanHalf || c.moreThanHalf)
  | .sAndAnotherSOrC a b => a.moreThanHalf && b.moreThanHalf
  | .executorAndBeneficiaryOfSameEstate bequest => !bequest
  | _ => true

def Majority (s : Share) := 100*s.numerator > 50*s.denominator

def Enumerated267 : Pair267 → Prop
  | .family k => k ∈ [Kin267.siblingFullOrHalf,.spouse,.ancestorOrLinealDescendant]
  | .individualAndCorporation s | .fiduciaryAndCorporation s => Majority s
  | .corporationAndPartnership a b c => (Majority c ∨ Majority b) ∧ Majority a
  | .sAndAnotherSOrC a b => Majority b ∧ Majority a
  | .executorAndBeneficiaryOfSameEstate bequest => ¬bequest
  | .corporationsInSameControlledGroup267f | .grantorAndFiduciary
  | .fiduciariesOfSeparateTrustsWithCommonGrantor | .fiduciaryAndBeneficiaryOfSameTrust
  | .fiduciaryAndBeneficiaryOfSeparateTrustsWithCommonGrantor
  | .controllerOrIndividualWhoseFamilyControls501Organization => True

theorem attribution_then_majority (p : Pair267) : p.included ↔ Enumerated267 p := by
  have kin (k : Kin267) : k ≠ .other ↔ k ∈
      [Kin267.siblingFullOrHalf,.spouse,.ancestorOrLinealDescendant] := by cases k <;> simp
  cases p <;> simp [Pair267.included,Enumerated267,Share.moreThanHalf,Majority,←kin] <;> grind

inductive MarketCharge where
  | leadAcidBattery | lumber | tire | coveredElectronic | otherElectronicActFee
  | other | part21point1
  deriving DecidableEq, Repr, ToJson, FromJson

structure ChargeScope where
  day : Date
  relations : List Pair267
  charge : MarketCharge
  independentlyAdministeredUnderPart30 : Bool
  deriving Repr, ToJson, FromJson

def countForChapter (x : ChargeScope) :=
  match x.charge with
  | .part21point1 => false
  | .other => x.independentlyAdministeredUnderPart30
  | .otherElectronicActFee => x.day.stamp ≥ 20250627 || x.independentlyAdministeredUnderPart30
  | _ => true

def CoveredCharge (x : ChargeScope) :=
  x.charge ≠ .part21point1 ∧
    (x.independentlyAdministeredUnderPart30 ∨
     x.charge ∈ [MarketCharge.leadAcidBattery,.lumber,.tire,.coveredElectronic] ∨
     (x.charge = .otherElectronicActFee ∧ 20250627 ≤ x.day.stamp))

structure ChapterFacts where
  related267b : Bool
  feeCategoryWithinAct : Bool
  deriving Repr, ToJson, DecidableEq

def fees2025 (x : ChargeScope) : ChapterFacts :=
  ⟨x.relations.any Pair267.included,countForChapter x⟩
def MarketMeaning (x : ChargeScope) (r : ChapterFacts) :=
  (r.related267b ↔ ∃ p ∈ x.relations, Enumerated267 p) ∧
  (r.feeCategoryWithinAct ↔ CoveredCharge x)

def preciseRelations (rs : List Pair267) :=
  rs.all (fun r => r.shares.all (fun s => s.valid && s.denominator > 0))

def attributionGap := "Ownership percentages with positive denominator after §267 attribution"
def formerFees := "CA:6041.2@RTC6041.2.20214212"
def revisedFees := "CA:6041.2@RTC6041.2.2025171"

def marketplaceCharges (x : ChargeScope) :=
  requireFacts (preciseRelations x.relations) attributionGap <|
    underText (versionAt formerFees revisedFees 20250627 x.day) revisedFees x.day (fees2025 x)

def ChapterFees (x : ChargeScope) (y : Outcome (Enactment ChapterFacts)) :=
  Supported (preciseRelations x.relations) attributionGap
    (VersionOf (SelectedText formerFees revisedFees 20250627 x.day) revisedFees x.day (MarketMeaning x) y) y

theorem related_person_and_covered_fee (x : ChargeScope) (y : Outcome (Enactment ChapterFacts)) :
    marketplaceCharges x = y ↔ ChapterFees x y := by
  have c : countForChapter x ↔ CoveredCharge x := by
    cases h : x.charge <;> simp [countForChapter,CoveredCharge,h,or_comm]
  have rel : x.relations.any Pair267.included ↔ ∃ p ∈ x.relations, Enumerated267 p := by
    simp [attribution_then_majority]
  apply supported Iff.rfl
  apply edition (takes_effect _ _ _ _)
  rintro ⟨a,b⟩
  simp [fees2025,MarketMeaning,←rel,←c]
  grind

def pairedSale : ChargeScope :=
  ⟨⟨2025,6,27⟩,[.individualAndCorporation ⟨51,100⟩],.coveredElectronic,false⟩
def applicableCharge := rule ChapterFees marketplaceCharges related_person_and_covered_fee pairedSale

theorem electronic_category_at_change :
    ¬countForChapter {pairedSale with charge := .otherElectronicActFee,day := ⟨2025,6,26⟩} ∧
    countForChapter {pairedSale with charge := .otherElectronicActFee} ∧
    ¬(Pair267.individualAndCorporation ⟨1,2⟩).included := by decide +kernel

end TaxLaw.CheckCorporate
