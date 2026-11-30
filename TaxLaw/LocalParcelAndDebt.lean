import TaxLaw.CompanyBusinessTests
import TaxLaw.RepairAndPay
import TaxLaw.LienDateValues
import TaxLaw.AppraisalWindow
import TaxLaw.RollAmounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open BaseYear

/-- Land and improvements can have different base years. Each index
    list starts just after the relevant base and is chronological. -/
structure AssessedComponent where
  base : Nat
  indices : List Annual
  market : Nat
  removedFactored : Nat
  deriving Repr, ToJson, FromJson

def parcelPart (x : AssessedComponent) : Option BaseYear.Part := do
  let factored ← compound x.base x.indices
  guard (x.removedFactored <= factored)
  return ⟨factored,x.market,x.removedFactored⟩

structure ParcelMeasurements where
  land : AssessedComponent
  improvements : AssessedComponent
  qualifyingUnitAndLaterLien : Bool
  calamity : Bool
  ordinance : Bool
  under170 : Option Nat
  voluntaryRemoval : Bool
  previousDecline : Bool
  deriving Repr, ToJson, FromJson

def indexBothParts (x : ParcelMeasurements) : Option UnitCase := do
  guard x.qualifyingUnitAndLaterLien
  let land ← parcelPart x.land
  let buildings ← parcelPart x.improvements
  return ⟨true,true,land,buildings,x.calamity,x.ordinance,x.under170,x.voluntaryRemoval,x.previousDecline⟩

def parcelAfterDecline (x : ParcelMeasurements) := (indexBothParts x).bind BaseYear.taxable

def appraisalBothComponents (x : ParcelMeasurements) : List Finding :=
  let rule := instructionIf true
  let v := parcelAfterDecline x
  let active := v.isSome
  let altered := active && (x.voluntaryRemoval || (x.calamity && !x.ordinance))
  let a := (parcelPart x.land).getD ⟨0,0,0⟩
  let b := (parcelPart x.improvements).getD ⟨0,0,0⟩
  let value := (v.map (·.value)).getD 0
  let uses := fun (c : CPI) => (x.land.indices++x.improvements.indices).any (fun q => q.fiscalSeries == c)
  [centsIf active value ++ reviewIf (!active) "Verify appraisal unit, index series, base dates, ordinance and damage.",
   centsIf active (a.factored+b.factored),
   instructionIf (uses .april2212) "Before 1985 use §2212 cost of living.",
   instructionIf (uses .december) "After January 1, 1985 through 1997 use December all-items California CPI to nearest .001 percent.",
   instructionIf (uses .october) "From 1998 use October all-items California CPI to nearest .001 percent.",
   ratioIf active 2 100 ++ rule "Annual increase ceiling.",
   centsIf active (a.fullCash+b.fullCash) ++ rule "Lien-date market value recognizes decline from any cause.",
   centsIf altered value,
   centsIf altered (separately a),
   centsIf altered (separately b),
   instructionIf altered "Omit destroyed or removed components. Use resulting base until restoration, repair, reconstruction or legal reset.",
   centsIf (active && x.calamity && x.ordinance) value,
   instructionIf x.qualifyingUnitAndLaterLien "Normally separately appraised or commonly traded unit.",
   instructionIf (v.any (·.reappraiseNow)) "Reappraise at this lien without requiring appeal." ++ instructionIf (v.any (·.againNextLien)) "Continue annual market reappraisal until market exceeds indexed base."]

def appraisalDefectRows (x : RealEstateLaw.Correction) : List Finding :=
  let rule := instructionIf true
  let q := RealEstateLaw.correctionFacts x
  let ok := (RealEstateLaw.initialValue "51.5" (.error x)).isSome && x.under110point1a2
  let clerical := match x.defect with | .mechanicalWithoutJudgment _ => true | _ => false
  let allowed := ok && (power q == .permitted || power q == .requiredIn q.discoveryFY)
  [countIf (ok && power q == .requiredIn q.discoveryFY) q.discoveryFY ++ reviewIf (!ok) "Verify §110.1(a)(2), chronology and assessment year.",
   dateIf (ok && x.defect == .valueJudgment) ⟨x.establishedYear+4,7,1⟩ ++ instructionIf (ok && power q == .tooLate) "Too late to correct value judgment.",
   instructionIf (ok && x.defect != .valueJudgment) "Exclude clerical error, taxpayer fraud, concealment, misrepresentation or missing required information from judgment rule.",
   centsIf allowed x.correctedCents ++ instructionIf (allowed && x.correctedCents < x.originalCents) "Grant cancellation or refund." ++ instructionIf (allowed && x.correctedCents > x.originalCents) "Impose escape assessment.",
   instructionIf (ok && clerical && tooLate q) "Require clear and convincing evidence including office papers." ++ instructionIf (ok && clerical && !tooLate q) "Require preponderance." ++ reviewIf (ok && power q == .evidenceMissing) "Clerical defect insufficiently proved.",
   rule "Use section-specific definitions.",
   rule "Assessment year under §118.",
   instructionIf clerical "Mechanical, mathematical or recording defect. Prove unintended value without appraisal judgment."]

def methodByRestriction (x : BaseYear.Restricted) : List Finding :=
  let actual := exceptionMethod x
  [instructionIf (actual == .articles421and439) "Enforceable restriction. Apply articles beginning at §§421 and 439.",
   instructionIf (actual == .article431) "Timberland. Apply article beginning at §431.",
   instructionIf (actual == .constitutional10) "Golf course. Apply Article XIII §10.",
   instructionIf (actual == .constitutional11) "Apply Article XIII §11 valuation."]

def replantedBase (x : BaseYear.Crop) : List Finding :=
  let ok := x.fruitNutOrVineExemptXIII3i && (RealEstateLaw.initialValue "53" (.planting x)).isSome
  [centsIf (ok && !replacements x) x.firstTaxableLienFullCash,
   centsIf (ok && replacements x) (replaced x) ++ instructionIf (ok && replacements x)
     "Ordinance and written certification. Same parcel, solely disease replacement under age 15. Preserve indexed base only to equivalent density."]

def equalizationBaseYears (x : Parcel.Filed) : List Finding :=
  let applyNow := Parcel.canApply x
  let modern := Parcel.newBase x.reason
  let corrected := match x.reason with | .corrected _ => true | _ => false
  let old := match x.reason with | .original1975 => true | _ => false
  let appealed := match x.reason with | .appealed1975 => true | _ => false
  [instructionIf applyNow "Apply in current §1603 or §1840 period." ++
      instructionIf (!applyNow) "Application unavailable on these base-year facts.",
   instructionIf appealed "1975 decision including remand is conclusive.",
   instructionIf old "§110.1(a)(1) value final unless application by regular 1980 period. Result conclusive.",
   instructionIf modern "§110.1(a)(2) value final absent application within enrollment year plus three. Result conclusive.",
   instructionIf corrected "§51.5 correction final absent application in correction year plus three. Result conclusive.",
   countIf applyNow x.year ++ instructionIf applyNow "Reduction effective from appeal year forward.",
   instructionIf true "Preserve separate appeal of a new §51 value.",
   instructionIf x.finalDecisionOnApplicationIncluding620Or1605 "Conclusive base including decisions under §§620 and 1605."]

structure LocalDebtRoll where
  taxableAssessedCents : Nat
  fiscalYear : Nat
  debt : CountyCharge.Debt
  educationCode : Bool := false
  deriving Repr, ToJson, FromJson

def parcelLevyAndDebt (x : LocalDebtRoll) : List Finding :=
  let d := x.debt
  let ordinary := (RealLaw.adValoremRate (RealLaw.ratio x.fiscalYear)).getD 0
  let active := x.fiscalYear >= 1978
  let debtValid := d.voterApproval.valid && d.voterApproval.year <= x.fiscalYear
  let debt := RealLaw.collected ⟨x.taxableAssessedCents,d.necessaryAuthorizedRatePPM,false⟩
  let first := active && (x.educationCode || (debtValid && d.debtApprovedByVoters && d.voterApproval.stamp < 19780701))
  [centsIf first debt ++ instructionIf first "Pre-July 1978 debt service or specified school levy. Gross up for redevelopment allocation.",
   centsIf active (RealLaw.collected ⟨x.taxableAssessedCents,ordinary,false⟩) ++
    ratioIf active ordinary 1000000 ++ instructionIf active "After redevelopment, distribute under Government Code through 1978–79, then RTC. Penalties and judgment interest under §§4653.6, 4655.4 and 4658.4.",
   centsIf (active && debtValid && RealLaw.voted d) debt ++
    reviewIf (active && !first && !(debtValid && RealLaw.voted d)) "Check any independent debt authority."]

def landUpHouseDown (lost : Bool) : ParcelMeasurements :=
  let y : Annual := ⟨20250701,.october,335150,343575⟩
  ⟨⟨10000000,[y],14000000,0⟩,⟨30000000,[y],25000000,if lost then 4000000 else 0⟩,
    true,lost,false,none,false,true⟩

theorem disaster_caps_land_and_house_separately :
    (parcelAfterDecline (landUpHouseDown false)).map (·.value) = some 39000000 ∧
    (parcelAfterDecline (landUpHouseDown true)).map (·.value) = some 35200000 := by decide +kernel

def taxDebtOfParcel (votes : Nat) : LocalDebtRoll :=
  { taxableAssessedCents := 35200000, fiscalYear := 2025,
    debt := ⟨⟨2024,11,5⟩,true,true,12000,votes,none,false,1250⟩ }

theorem two_thirds_actual_ballots_inclusive :
    RealLaw.voted (taxDebtOfParcel 8000).debt = true ∧
    RealLaw.voted (taxDebtOfParcel 7999).debt = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
