import TaxLaw.DeductibleExpenses
import TaxLaw.HealthAccounts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

/-- §223(c). A liability category means substantially all insurance
    coverage is for the enumerated liabilities. -/
inductive SupplementalBenefit where
  | workersCompensation | tort | property | specifiedLiabilities
  | specifiedIllness | fixedHospitalBenefit
  | accidentDisabilityDentalVisionOrLongTermCare | telehealth
  | fsaGrace (balance : Nat) (qualifying106eTransferCents : Option Nat)
  | serviceConnectedVA | surpriseBillingLaw | directPrimaryCare | other
  deriving DecidableEq, Repr, ToJson, FromJson

def liabilityInsurance : SupplementalBenefit → Bool
  | .workersCompensation | .tort | .property | .specifiedLiabilities => true
  | _ => false
def permittedInsurance (s : SupplementalBenefit) :=
  liabilityInsurance s || s == .specifiedIllness || s == .fixedHospitalBenefit

structure PrimaryCare where
  fixedFeeOnlyForPrimaryCareByQualifiedPractitioner : Bool
  generalAnesthesia : Bool
  prescriptionOtherThanVaccines : Bool
  nonambulatoryLaboratoryServices : Bool
  aggregateMonthlyFeesCents : Nat
  anyPlanCoversMultiplePeople : Bool
  deriving Repr, ToJson, FromJson

def onlyPrimary (c : PrimaryCare) :=
  c.fixedFeeOnlyForPrimaryCareByQualifiedPractitioner && !c.generalAnesthesia &&
  !c.prescriptionOtherThanVaccines && !c.nonambulatoryLaboratoryServices
def feeCap2026 (c : PrimaryCare) := if c.anyPlanCoversMultiplePeople then 30000 else 15000
def dpcException2026 (c : PrimaryCare) :=
  onlyPrimary c && c.aggregateMonthlyFeesCents ≤ feeCap2026 c

structure Supplement where
  nonHDHP : Bool
  overlaps : Bool
  typeOfBenefit : SupplementalBenefit
  deriving Repr, ToJson, FromJson

def ignored2025 : SupplementalBenefit → Bool
  | .fsaGrace balance transfer => balance == 0 || transfer == some balance
  | .directPrimaryCare | .other => false
  | _ => true
def conflict (s : Supplement) := s.nonHDHP && s.overlaps && !ignored2025 s.typeOfBenefit

inductive EarlyBenefit where
  | permittedPrevention | telehealth | surpriseBillingLaw
  | insulin (licensedOrDeemedAndStillMarketed : Bool)
  | disqualifying
  deriving DecidableEq, Repr, ToJson, FromJson

def permittedEarly : EarlyBenefit → Bool
  | .insulin licensed => licensed
  | .disqualifying => false
  | _ => true

structure HealthMonth where
  firstDayPlan : HSA.Plan
  deductibleInNetwork : Nat
  maximumInNetworkIncludingDeductibleExcludingPremium : Nat
  outOfNetworkDeductibleAndMaximum : Option (Nat × Nat)
  substantiallyAllPermittedCoverage : Bool
  bronzeOrCatastrophic : Bool
  exchangeIndividualCoverage : Bool
  benefitsBeforeDeductible : List EarlyBenefit
  otherHDHPRequirementsMet : Bool
  otherCoverage : List Supplement
  medicareEntitlementByFirstDay : Bool
  deriving Repr, ToJson, FromJson

def toHealthMonth (m : HealthMonth) : Medical.Month :=
  ⟨m.firstDayPlan,m.deductibleInNetwork,m.maximumInNetworkIncludingDeductibleExcludingPremium,
    m.otherHDHPRequirementsMet && !m.substantiallyAllPermittedCoverage &&
      m.benefitsBeforeDeductible.all permittedEarly,
    m.medicareEntitlementByFirstDay || m.otherCoverage.any conflict⟩

def accountCoverage (m : HealthMonth) := Medical.classify (toHealthMonth m)

theorem network_boundary (m : HealthMonth) (rates : Nat × Nat) :
    accountCoverage {m with outOfNetworkDeductibleAndMaximum := some rates} = accountCoverage m := rfl
theorem telehealth_safe_harbor (m : HealthMonth) :
    accountCoverage {m with benefitsBeforeDeductible := .telehealth :: m.benefitsBeforeDeductible}
      = accountCoverage m := by
  simp [accountCoverage,toHealthMonth,permittedEarly]
theorem bronze_alone_in_2025 (m : HealthMonth) :
    accountCoverage {m with bronzeOrCatastrophic := true, exchangeIndividualCoverage := true} =
      accountCoverage m := rfl
theorem overlap_disqualifies (m : HealthMonth) (b : Supplement) (yes : conflict b) :
    accountCoverage {m with otherCoverage := b :: m.otherCoverage} = .ineligible := by
  simp [accountCoverage,Medical.classify,Medical.hdhp,toHealthMonth,yes]

/-- The effective date of §71306 is plan years after 2024. §§71307–71308
    apply to months after 2025. All the monthly data here are for 2025. -/
def monthRows (m : HealthMonth) (c : PrimaryCare) : List (List (Norm Effect)) :=
  let has := fun k => m.otherCoverage.any (·.typeOfBenefit == k)
  let any := fun (p : SupplementalBenefit → Bool) => m.otherCoverage.any fun r => p r.typeOfBenefit
  let grace := any fun k => match k with | .fsaGrace .. => true | _ => false
  let family := m.firstDayPlan == .family
  let single := m.firstDayPlan == .individual
  let minimum := if family then 3300 else 1650
  let top := if family then 16600 else 8300
  let network := m.outOfNetworkDeductibleAndMaximum.isSome
  let early := fun b => m.benefitsBeforeDeductible.contains b
  let row := fun (test : Bool) (s : String) => [clause test False (Effect.instruction s)]
  let boundary := fun (test : Bool) n => [clause test False (Effect.dollars n)]
  let later := fun (test : Bool) (s : String) => [clause test True (Effect.instruction s)]
  let hd := Medical.hdhp false {(toHealthMonth m) with medicareOrDisqualifyingCoverage := false}
  [row true "Definitions for this section.",
   [clause hd (m.otherCoverage.any conflict) (.instruction "Eligible under (c)(1). Test Medicare separately under (b)(7).")],
   row hd "HDHP coverage on the first day.",
   row (m.otherCoverage.any conflict) "Conflicting plan.",
   row (m.otherCoverage.any (·.nonHDHP)) "Other plan lacks HDHP status.",
   row (m.otherCoverage.any (fun s => s.nonHDHP && s.overlaps)) "Other plan duplicates a covered benefit.",
   row (any ignored2025) "Disregard protected coverage.",
   row (any permittedInsurance) "Permitted insurance.",
   row (has .accidentDisabilityDentalVisionOrLongTermCare || has .telehealth) "Permitted coverage.",
   row grace "Test FSA grace period.",
   row (any fun k => match k with | .fsaGrace n _ => n == 0 | _ => false) "Zero balance.",
   row (any fun k => match k with | .fsaGrace n t => t == some n | _ => false) "Entire balance transferred under §106(e).",
   row (has .serviceConnectedVA) "Disregard service-connected VA treatment.",
   row (has .surpriseBillingLaw) "Disregard qualifying surprise-billing protection.",
   later (has .directPrimaryCare && dpcException2026 c) "Direct primary care exception starts in 2026.",
   later (has .directPrimaryCare) "Apply the statutory service definition.",
   later (onlyPrimary c) "Fixed periodic fee for primary care alone.",
   later (c.aggregateMonthlyFeesCents > feeCap2026 c) "Aggregate monthly fees over the ceiling.",
   later (!onlyPrimary c) "Outside the definition.",
   later c.generalAnesthesia "General anesthesia excluded.",
   later c.prescriptionOtherThanVaccines "Prescription other than vaccines.",
   later c.nonambulatoryLaboratoryServices "Lab services atypical for ambulatory primary care.",
   later true "Treasury rulemaking after consultation with HHS.",
   row hd "High deductible health plan.",
   row (m.deductibleInNetwork ≥ minimum) "Deductible meets adjusted minimum.",
   boundary single 1650,
   boundary family 3300,
   row (m.maximumInNetworkIncludingDeductibleExcludingPremium ≤ top) "Within out-of-pocket maximum.",
   boundary single 8300,
   boundary family 16600,
   row m.substantiallyAllPermittedCoverage "Insufficient as the primary HDHP.",
   row (early .permittedPrevention) "Preventive care protected.",
   row network "Apply network rules.",
   row network "Ignore higher out-of-network out-of-pocket limit.",
   row network "Disregard out-of-network deductible under (b)(2).",
   row (early .telehealth) "Telehealth deductible exception.",
   row (early .surpriseBillingLaw) "Protection before the deductible.",
   row (early (.insulin true)) "Selected insulin protected.",
   row (early (.insulin true) || early (.insulin false)) "Apply the insulin definitions.",
   row (early (.insulin true)) "Any type or dosage form.",
   row (early (.insulin true)) "Licensed or deemed licensed and still marketed.",
   later (m.bronzeOrCatastrophic && m.exchangeIndividualCoverage) "Deemed HDHP starting in 2026.",
   later m.exchangeIndividualCoverage "Available through an individual Exchange.",
   later m.bronzeOrCatastrophic "Bronze or catastrophic coverage.",
   row (any permittedInsurance) "Permitted insurance under (c)(3).",
   row (any liabilityInsurance) "Substantially all for described liabilities.",
   row (has .workersCompensation) "Workers' compensation.",
   row (has .tort) "Tort liability.",
   row (has .property) "Ownership or use of property.",
   row (has .specifiedLiabilities) "Similar liability specified by regulation.",
   row (has .specifiedIllness) "Specified disease or illness.",
   row (has .fixedHospitalBenefit) "Fixed periodic hospital benefit.",
   row family "Coverage other than self-only.",
   row true "Archer MSA as defined in §220(d)."]

def regularMonth (telehealth : Bool) : HealthMonth :=
  ⟨.individual,1650,8300,some (10000,20000),false,false,false,
    [.permittedPrevention],true,[⟨true,true,if telehealth then .telehealth else .directPrimaryCare⟩],false⟩

end TaxLaw.IncomeDeductionsLaw
