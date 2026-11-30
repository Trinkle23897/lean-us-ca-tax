import TaxLaw.CompanyDispositionBasis
import TaxLaw.DividendBeforeSale
import TaxLaw.MultipleIntangibles
import TaxLaw.SubdividedLots
import TaxLaw.CapitalLossParts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def stockReductionRows (x : Disposition.DividendFacts) : List Finding :=
  let v := ReplacementLaw.adjustStock true x
  let r := v.bind (fun d => match d with
    | .adjust _ b _ g _ => some (b,g)
    | _ => none)
  [optionalAmount (r.map (·.1)) ++ optionalAmount (r.map (·.2)) ++
     instructionIf (v == some .unchanged) "Basis unchanged." ++
     reviewIf v.isNone "Check the dividend, purchased stock and validity of any claimed reference deduction.",
   amountIf r.isSome (ReplacementLaw.allowedDividend true x),
   amountIf r.isSome (Disposition.grossDividend true x) ++ instructionIf r.isSome "Apply §§24451–24454.",
   amountIf r.isSome x.sec24452b,
   instructionIf r.isSome "Use §24453(b) for §301(c)(2)."]

def dividendOnCommonShares := ReplacementLaw.ordinaryFacts (ReplacementLaw.commonExample 0)

/-- Input indices identify sales where the requisite substantial, enhancing
    improvement is attributable through an S company in which the seller held shares. -/
structure LandDevelopmentHere where
  tract : Markets.Tract
  year : Nat
  throughSOwner : List Nat
  deriving Repr, ToJson, FromJson

def attributedTract (x : LandDevelopmentHere) : Markets.Tract :=
  {x.tract with lotsThisYear := x.tract.lotsThisYear.zipIdx.map (fun (lot,i) =>
      { lot with relevantSubstantialImprovementAndEnhancement :=
          lot.relevantSubstantialImprovementAndEnhancement || x.throughSOwner.contains i }) }

def landExceptionHere (x : LandDevelopmentHere) : Bool :=
  x.year ≥ 1997 && !x.tract.lotsThisYear.isEmpty &&
    x.throughSOwner.all (· < x.tract.lotsThisYear.length) && Markets.safeHarbor (attributedTract x)

def landHereRows (x : LandDevelopmentHere) : List Finding :=
  let ok := landExceptionHere x
  let r := Markets.tractIncome (attributedTract x)
  [instructionIf (x.year ≥ 1997) "Apply §1237 state modifications.",
   balanceIf ok r.ordinary ++ balanceIf ok r.capital.long ++
    instructionIf (x.year ≥ 1997 && x.tract.cCorporation) "C corporation excluded.",
   instructionIf (x.year ≥ 1997 && !x.throughSOwner.isEmpty) "Attribute the S corporation improvements to its shareholder." ++
     reviewIf (!x.throughSOwner.all (· < x.tract.lotsThisYear.length)) "Verify which lots were improved."]

def soldBySOwner (made : Bool) : LandDevelopmentHere :=
  ⟨(Markets.tractExample 5 300 false).sales,2025,if made then [0] else []⟩

theorem owner_improvement_ends_seven_year_safe_harbor :
    landExceptionHere (soldBySOwner false) ∧ !(landExceptionHere (soldBySOwner true)) := by decide +kernel

def stateLossDestination (x : Periods.CompanyLoss) : List Finding :=
  let q := Periods.company true x
  let schedule := match q with | .carryYears s _ => some s | _ => none
  let ric := match q with | .firstDay g => some g | _ => none
  [optionalAmount (schedule.map (·.forwardShort.ordinary)) ++
     optionalAmount (schedule.map (·.forwardShort.foreign)) ++
     instructionIf schedule.isSome "Carry ordinary and foreign-expropriation losses as short-term." ++
     instructionIf ric.isSome "Preserve RIC character at the start of the next taxable year." ++
     balanceIf ric.isSome ((ric.map (·.short)).getD 0) ++ balanceIf ric.isSome ((ric.map (·.long)).getD 0),
   amountIf true 0 ++ instructionIf true "No corporate capital loss carryback.",
   instructionIf true "Omit §1212(a)(4).",
   instructionIf true "Omit §§1212(b) and (c), including the §1256 carryback."]

def stateIntangibleRows (co : Bool) (q : String × AssetCharacterLaw.Collation) : List Finding :=
  let k := if co then AssetCharacterLaw.Law.business else .personal
  let r := AssetCharacterLaw.together k q.2
  [instructionIf ((AssetCharacterLaw.extra k).contains q.1) "Treat this state deduction as amortization.",
   amountIf true r.2 ++ instructionIf r.1 "Aggregate related §197 dispositions from 2010, excluding assets sold below basis."]

def stateLogo (co : Bool) := (if co then "24356.2" else "17252.5", AssetCharacterLaw.logo 2010)

structure ContinuingCareLoan where
  year : Nat
  originalLoanYear : Nat
  lenderOrSpouseAgeAtClose : Nat
  writtenLifetimeHealthDependentHousingAndCare : Bool
  facilityOffersIndependentAndAssistedOrNursingAtClose : Bool
  substantiallyAllIndependentResidentsCovered : Bool
  traditionalNursingHome : Bool
  otherFacilityAndContractRequirements : Bool
  otherwiseImputed7872 : Nat
  deriving Repr, ToJson, FromJson

def eligibleCareContract (x : ContinuingCareLoan) : Bool :=
  x.year ≥ 2010 && x.originalLoanYear ≤ x.year && x.lenderOrSpouseAgeAtClose ≥ 62 &&
    x.writtenLifetimeHealthDependentHousingAndCare && x.facilityOffersIndependentAndAssistedOrNursingAtClose &&
    x.substantiallyAllIndependentResidentsCovered && !x.traditionalNursingHome &&
    x.otherFacilityAndContractRequirements

def careImputation (x : ContinuingCareLoan) :=
  if eligibleCareContract x then 0 else x.otherwiseImputed7872

def careLoanRows (q : ContinuingCareLoan) : List Finding :=
  [amountIf (q.originalLoanYear ≤ q.year) (careImputation q),
   instructionIf (eligibleCareContract q) "§7872(h) exemption regardless of origination date."]

def oldCareContract (age : Nat) : ContinuingCareLoan :=
  ⟨2025,2007,age,true,true,true,false,true,10900⟩

theorem old_loan_qualifies_at_62 :
    careImputation (oldCareContract 61) = 10900 ∧ careImputation (oldCareContract 62) = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
