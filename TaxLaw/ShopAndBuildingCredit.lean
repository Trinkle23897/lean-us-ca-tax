import TaxLaw.SmallEmployerCover
import TaxLaw.CleanProperty

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive StarProgram where
  | single
  | manufactured
  | multi
  deriving Repr, DecidableEq, ToJson, FromJson

structure EfficientResidence where
  program : StarProgram
  programEligible : Bool
  domesticUnit : Bool
  builderOrManufacturerWithBasis : Bool
  substantialReconstruction : Bool
  substantiallyComplete : California.Date
  firstAcquired : California.Date
  acquiredFromBuilderForResidence : Bool
  leased : Bool
  writtenVerifiableCertificateIssuedBeforeAcquisition : Bool
  nationalSingle31 : Bool
  nationalSingle32 : Bool
  applicableProgramAsOfJanuary : Nat
  programAtThatDateMet : Bool
  regionalMetOrInapplicable : Bool
  zeroReadyOrRecognizedSuccessor : Bool
  wagesAndRecordsForAllContractors : Bool
  wageFailureCured : Bool
  costsExcluding47And48aConfirmed : Bool
  deriving Repr, ToJson, FromJson

def standardYear (x : EfficientResidence) := max 2023
  (x.firstAcquired.year - if x.program == .multi then 3 else 2)
def programStandard (x : EfficientResidence) :=
  x.applicableProgramAsOfJanuary == standardYear x && x.programAtThatDateMet
def starLevel (x : EfficientResidence) :=
  programStandard x &&
    match x.program with
    | .single => x.regionalMetOrInapplicable &&
        (if x.firstAcquired.year < 2025 then x.nationalSingle31 else x.nationalSingle32)
    | .manufactured => true
    | .multi => x.regionalMetOrInapplicable

def completeForAcquisition (x : EfficientResidence) :=
  x.substantiallyComplete.valid && x.substantiallyComplete.stamp > 20050808 &&
    x.substantiallyComplete.stamp ≤ x.firstAcquired.stamp
def buildingGrant (year : Nat) (x : EfficientResidence) :=
  let ready := x.programEligible && x.domesticUnit && x.builderOrManufacturerWithBasis &&
    completeForAcquisition x && x.firstAcquired.year == year && year ≥ 2023 &&
    x.acquiredFromBuilderForResidence && x.writtenVerifiableCertificateIssuedBeforeAcquisition
  Marketplace.homeGrant ⟨x.firstAcquired,ready,starLevel x,x.zeroReadyOrRecognizedSuccessor,
    x.program == .multi,x.wagesAndRecordsForAllContractors || x.wageFailureCured,
    x.costsExcluding47And48aConfirmed⟩

theorem efficient_home_sunset (year : Nat) (x : EfficientResidence)
    (late : x.firstAcquired.stamp > 20260630) : buildingGrant year x = 0 := by
  simp [buildingGrant,Marketplace.homeGrant,late]

theorem single_requires_new_standard (x : EfficientResidence) (p : x.program = .single)
    (new : x.firstAcquired.year ≥ 2025) (old : ¬x.nationalSingle32) : starLevel x = false := by
  have h : ¬x.firstAcquired.year < 2025 := by omega
  simp [starLevel,p,h,old]

def efficientRows (x : EfficientResidence) : CreditRows :=
  let year := x.firstAcquired.year
  let n := buildingGrant 2025 x
  let has := decide (n > 0)
  let multi := x.program == .multi
  let single := x.program == .single
  let manufactured := x.program == .manufactured
  let zero := x.zeroReadyOrRecognizedSuccessor
  let upgrade := x.wagesAndRecordsForAllContractors || x.wageFailureCured
  let greater := has && multi && upgrade
  let standard := fun (b : Bool) => clause b False (CreditEffect.date ⟨standardYear x,1,1⟩)
  let known := x.costsExcluding47And48aConfirmed && x.firstAcquired.valid && x.substantiallyComplete.valid
  [[money known n, clause (!known) False (.review "Resolve acquisition, completion and coordination of costs before claiming credit.")],
   [note x.builderOrManufacturerWithBasis "Constructor or manufactured home producer held basis."],
   [clause (x.acquiredFromBuilderForResidence && year == 2025) False (.date x.firstAcquired)],
   [money has n],
   [note (has && !multi) "Single-family or manufactured program."],
   [money (has && !multi && !zero) 2500],
   [money (has && !multi && zero) 5000],
   [note (has && multi) "Multifamily program."],
   [clause (has && multi && !zero) upgrade (.dollars 500)],
   [clause (has && multi && zero) upgrade (.dollars 1000)],
   [note known "Apply the contractor and dwelling definitions."],
   [note x.builderOrManufacturerWithBasis "Eligible contractor."],
   [note (x.builderOrManufacturerWithBasis && !manufactured) "Home constructor."],
   [note (x.builderOrManufacturerWithBasis && manufactured) "Manufactured home producer."],
   [note has "Qualified new dwelling unit."],
   [note x.domesticUnit "Located in the United States."],
   [clause (completeForAcquisition x) False (.date x.substantiallyComplete)],
   [note (starLevel x || zero) "Energy requirements met."],
   [note x.substantialReconstruction "Include substantial reconstruction or rehabilitation."],
   [note x.acquiredFromBuilderForResidence (if x.leased then "Acquired by lease." else "Acquired by purchase.")],
   [note (starLevel x) "Meets applicable Energy Star requirements."],
   [note zero "DOE zero energy ready home under January 2023 program or accepted successor."],
   [note (starLevel x && !multi) "Meets single-family or manufactured standard."],
   [note (starLevel x && single) "National and location-specific standards met."],
   [note (single && year < 2025 && x.nationalSingle31) "ENERGY STAR 3.1."],
   [note (single && year ≥ 2025 && x.nationalSingle32) "ENERGY STAR 3.2."],
   [standard (single && programStandard x && x.regionalMetOrInapplicable)],
   [standard (manufactured && programStandard x)],
   [note (multi && starLevel x) "Multifamily national and regional requirements met."],
   [standard (multi && programStandard x)],
   [standard (multi && x.regionalMetOrInapplicable)],
   [note has "Use Treasury certification and calculation rules."],
   [note x.writtenVerifiableCertificateIssuedBeforeAcquisition "Written, verifiable envelope, equipment and efficiency ratings."],
   [money has n, note has "Reduce basis increase by credit. Disregard reduction for §42 building basis."],
   [note known "Remove expenses counted under §§47 or 48(a)."],
   [money greater n],
   [money (greater && !zero) 2500],
   [money (greater && zero) 5000],
   [note (multi && upgrade) "Include contractor and subcontractor laborers and mechanics at local prevailing wages."],
   [note (multi && x.wageFailureCured) "Apply §45(b)(7)(B) correction and penalty rules."],
   [note greater "Preserve wage records and file Form 7220."],
   [money (x.firstAcquired.valid && x.firstAcquired.stamp > 20260630) 0]]

def apartments (wage : Bool) : EfficientResidence :=
  ⟨.multi,true,true,true,true,⟨2024,11,19⟩,⟨2025,1,1⟩,true,true,true,true,true,
   2023,true,true,false,wage,false,true⟩

theorem last_acquisition_and_wage_boost :
    buildingGrant 2025 (apartments false) = 500 ∧
    buildingGrant 2025 (apartments true) = 2500 ∧
    buildingGrant 2026 {(apartments true) with
      firstAcquired := ⟨2026,6,30⟩
      zeroReadyOrRecognizedSuccessor := true} = 5000 ∧
    buildingGrant 2026 {(apartments true) with
      firstAcquired := ⟨2026,7,1⟩
      zeroReadyOrRecognizedSuccessor := true} = 0 := by decide +kernel

inductive ShopOrBuilding where
  | healthPremium (facts : SmallShop)
  | efficientResidential (facts : EfficientResidence)
  deriving Repr, ToJson, FromJson

def shopOrBuildingPlan : ShopOrBuilding → Plan CreditEffect
  | .healthPremium x => ⟨"US:45R",shopRows x⟩
  | .efficientResidential x => ⟨"US:45L",efficientRows x⟩
abbrev shopOrBuildingRule := readPlan shopOrBuildingPlan
theorem shopOrBuilding_cases (k : String) (x : ShopOrBuilding) (v : Judgments CreditEffect) :
    resolve (shopOrBuildingRule k) x = some v ↔ permits (shopOrBuildingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
