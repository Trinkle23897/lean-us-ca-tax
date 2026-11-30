import TaxLaw.FederalRateYears
import TaxLaw.LimitsOnCharitableTransfers
import TaxLaw.ProtectionOfDonatedLand
import TaxLaw.DonorProofAndFinalJudgment

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open AnnualTaxLaw (SchoolPayment schoolBar specifiedSchool)
open Charity

def limitPercent : Limit → Nat
  | .cash60 => 60
  | .public50 | .conservation50 => 50
  | .other30 | .capital30 => 30
  | .capital20 => 20
  | .conservation100 => 100

def californiaGiftLimit (p : Bool × Gift) : List EstimateLine :=
  let x := p.2
  let newer := AnnualTaxLaw.endsBeforeGift (10000*x.date.year+101)
  let rate := limitPercent (rowFor true p.1 x)
  let percent := fun (b : Bool) => [clause b False (Effect.rate rate 100)]
  let farm := x.group==.agriculturalResearchOnly
  let land := match x.item with | .conservation .. => true | _ => false
  [taxLine farm "Omit agricultural-research-only classification" ++ percent (farm && x.date.valid2025),
   taxLine (isMoney x.item) "Omit increased cash limit" ++ percent (isMoney x.item && x.date.valid2025),
   taxLine (land && newer) "Apply termination of increased conservation limit under January 2015 law" ++
     percent (land && x.date.valid2025)]

def namedProceeding (x : SchoolPayment) (n : Nat) := x.chargedComplaintInMassachusetts.isSome &&
  x.chargedComplaintInMassachusetts == complaints[n]?

def admissionsExpense (x : SchoolPayment) : List EstimateLine :=
  let charged := x.chargedComplaintInMassachusetts.any complaints.contains
  let finalVerdict := x.allAppealsExhausted && x.disposition != .other
  let named := fun n => taxLine (namedProceeding x n) "Listed complaint"
  [taxLine (schoolBar x) "Deny covered institutional gift or Edge business cost",
   taxLine charged "Charged in listed Massachusetts complaint",
   named 0,named 1,named 2,named 3,named 4,named 5,named 6,named 7,named 8,named 9,
   taxLine (charged && x.title18ArisingFromThatCharge && finalVerdict) "Final Title 18 guilt on same complaint",
   taxLine (x.unlawfulDeductionFoundInFinalJudgment || x.unlawfulDeductionFoundByFTB) "Unlawful deduction found",
   taxLine finalVerdict "Court finding, verdict or plea and remedies exhausted"]

/-- The missing historic return statement invokes §170(f)(19).
    It does not make a historic building subject to §170(h)(7)(A). -/
def exceedsPreservationCap (ca : Bool) (p : Preservation) :=
  !historic p.land && p.tiers.any fun t => aboveMultiple t && !aged t p.date && !family ca t
def missingPreservationReturn (p : Preservation) :=
  historic p.land && p.tiers.any fun t => aboveMultiple t && !t.historicReturnStatementAndInformation

theorem different_preservation_grounds (q : Preservation) (ca : Bool) (s : missingPreservationReturn q) :
    exceedsPreservationCap ca q = false := by
  simp only [missingPreservationReturn,Bool.and_eq_true] at s
  simp [exceedsPreservationCap,s.1]

structure ContributionProof where
  ordinary : Gift
  personalPremiumLinked : Bool
  appraisal : Charity.Appraisal
  conservation : Preservation
  deriving Repr,ToJson,FromJson

def stateContributionProof (x : ContributionProof) : List EstimateLine :=
  let s := x.ordinary
  let l := x.conservation
  let filed := s.california.filed.valid && s.california.filed.year≥2010
  let reviewLand := l.date.valid && l.date.year≥2024 && historic l.land && l.tiers.any aboveMultiple
  [taxLine (generalReceipt s.federal) "No section 170(f)(8) denial" ++
     taxLine (AnnualTaxLaw.substantiation true s) "Basic written-evidence test passed",
   baseLine x.personalPremiumLinked 0,
   taxLine filed "Apply federal qualified appraiser and appraisal rules" ++
     taxLine (filed && !requiredAppraisal x.appraisal) "Failure of property proof",
   baseLine (l.land.districtExteriorRestriction && l.claimed>10000) 0,
   taxLine s.donorFund "No separate section 170(f)(18) requirement",
   taxLine reviewLand "Require statement and information" ++
     taxLine (reviewLand && missingPreservationReturn l) "Deny deduction for missed disclosure"]

def stateConservationLaw (x : Preservation × Deed) : List EstimateLine :=
  let l := x.1
  let a := l.date.valid && l.date.year≥2024
  let disallowed := a && exceedsPreservationCap true l
  let allowed := AnnualTaxLaw.initialLand true l
  let corrected := effectiveDeed x.2
  [taxLine disallowed "Deny excess-multiple contribution" ++ baseLine allowed.isSome (allowed.getD 0) ++
     missingEstimate (a && allowed.isNone) "Check date, amounts, property, §47 and tier basis",
   taxLine a "Section 170(h)(7)(G) federal rulemaking excluded",
   taxLine ((limitations true disallowed l.date).contains "CA:19755")
     "Treat disallowance as listed transaction for section 19755 limitations only",
   quarterDate corrected.isSome x.2.original ++ taxLine (corrected.isSome) "Correction effective from original deed"]

def giftProofExample : ContributionProof :=
  ⟨fundGift false,false,AnnualTaxLaw.groupedArtwork 500001,AnnualTaxLaw.historicLand false⟩

theorem basis_exception_or_report :
    ¬exceedsPreservationCap true (landSample false) ∧ exceedsPreservationCap true (landSample true) ∧
    ¬exceedsPreservationCap true (AnnualTaxLaw.historicLand false) ∧
    AnnualTaxLaw.initialLand true (AnnualTaxLaw.historicLand false) = some 50001 ∧
    AnnualTaxLaw.initialLand false (AnnualTaxLaw.historicLand false) = some 0 := by decide

end TaxLaw.IncomeDeductionsLaw
