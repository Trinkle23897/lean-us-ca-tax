import TaxLaw.CompanyBusinessTests
import TaxLaw.EstateTaxOnOptionIncome

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open MinimumLaw

inductive PathFromGrant where
  | direct (facts : HoldTest)
  | succession (exercise : InheritedExercise) (singleShare : BasisInputs) (ird : Allocation691)
  deriving Repr, ToJson, FromJson

def inheritanceStockBasis (z : PathFromGrant) : Option InheritedBasis :=
  match z with
  | .succession ex b _ =>
    if succeeded ex && b.kind == ex.optionKind && b.fixedExercisePrice == ex.paid then inheritBasis b else none
  | .direct _ => none

def considerationAtExercise : PathFromGrant → Option EmployeeEffect
  | .direct q => transferTerms q
  | .succession ex _ _ => (exerciseAfterDeath ex).map Prod.fst

def optionIncomeTaxDeduction (z : PathFromGrant) : Option ShareOfTax := do
  let .succession _ _ tax := z | none
  let basis ← inheritanceStockBasis z
  guard (basis.includedOnSale > 0)
  exerciseDeduction tax basis

def transferOfOptionRows (z : PathFromGrant) : List Finding :=
  let event := considerationAtExercise z
  let price := match event with | some (.stockTransfer _ _ n) => some n | _ => none
  let year := match event with | some (.dispositionYear n _) => some n | _ => none
  let inherited := match z with | .succession .. => price.isSome | _ => false
  let estate := match z with | .succession ex _ _ => ex.successor == .estate && ex.optionKind == .purchase | _ => false
  let eligible := match z with | .direct y => y.exercisingHolderEligible1043 | _ => false
  let certificate := match z with | .direct y => y.pursuantToCertificate1043 | _ => false
  let b := inheritanceStockBasis z
  let d := optionIncomeTaxDeduction z
  [instructionIf price.isSome "Qualifying statutory exercise." ++ reviewIf event.isNone "Resolve statutory grant and exercise eligibility.",
   amountIf price.isSome 0,amountIf price.isSome 0,optionalAmount price,
   countIf year.isSome (year.getD 0) ++ instructionIf year.isSome "Include compensation and any employer deduction in disposition year. No chapter 24 withholding.",
   instructionIf inherited "Successor steps into exercise.",
   instructionIf inherited "Waive holding and subsequent employment requirements.",
   instructionIf (inherited && estate) "Any transfer by estate counts for §423(c).",
   shareIf d.isSome ((d.map (·.numerator)).getD 0) ((d.map (·.denominator)).getD 1),
   optionalAmount (b.map (·.basis)) ++ reviewIf (inherited && b.isNone) "Match strike and option kind. Verify §1014 option basis and adjustments.",
   optionalAmount (b.map (·.reduction)),optionalAmount (b.map (·.increase)),
   instructionIf (eligible && certificate) "Divestiture rule.",
   instructionIf eligible "§1043(b)(1) exercising holder.",
   instructionIf certificate "Pursuant to §1043(b)(2) certificate.",
   instructionIf (eligible && certificate) "Treat holding period as met."]

def estateExerciseOne : PathFromGrant :=
  .succession {(successorExample .estate) with paid := 85} ⟨.purchase,100,85,100,30,120,true⟩ exampleIRD

theorem embedded_option_value_not_counted_twice :
    (inheritanceStockBasis estateExerciseOne).map (·.basis) = some 115 ∧
    (inheritanceStockBasis estateExerciseOne).map (·.includedOnSale) = some 15 ∧
    (optionIncomeTaxDeduction estateExerciseOne).map (fun d => d.numerator / d.denominator) = some 5 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
