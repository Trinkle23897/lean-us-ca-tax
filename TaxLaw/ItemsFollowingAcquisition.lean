import TaxLaw.TransferredEarningsAccounts

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def operatingCarryRows (x : CarryFacts) : List Finding :=
  let c := x.closing
  let r := inherits381 c
  let inherit := r.join.isSome
  let parent := match c.via with | .liquidation => true | .reorganization .. => false
  let d := actual381 c
  let ordinary := inherit && !Reorg.formOnly (event381 c.via)
  let year := x.year
  let after := subsequentDays c year
  let total := calendarDays381 year
  let first := eligibleCarryYear x && validSuccessorYear c year
  let effective := first && after > 0
  let split := effective && after < total
  let cap := firstYearCapacity c year
  let e := x.earnings
  let accounts := earningsThroughEnd e total after
  [instructionIf inherit "Acquirer succeeds to specified corporate attributes." ++
     reviewIf r.isNone "Check domestic or cross-border closing requirements, reorganization, transferee, dates and elections.",
   instructionIf (inherit && parent) "Eligible §332 parent liquidation.",
   instructionIf (inherit && !parent) "Eligible §361 transfer under A, C, D, F or G.",
   dateIf ordinary d ++ instructionIf (inherit && !parent)
     "For D and G require substantially all assets and plan distribution of consideration and remaining assets.",
   instructionIf (inherit && !ordinary) "F continuity. Treat the acquirer for §381 as the same corporation without a change.",
   optionalDate (r.join.bind (·.forcedClose)),
   dateIf ordinary d,
   instructionIf ordinary "No subsequent acquirer NOL or capital loss carryback to predecessor years.",
   instructionIf inherit "Apply the separate limitations by tax attribute.",
   amountIf inherit x.operatingCarry,
   dateIf effective year.ends ++ instructionIf (first && !effective) "Start in the next taxable year.",
   shareIf first (after*x.taxableExcludingNOL) total ++
     amountIf first (min x.operatingCarry (cap x.taxableExcludingNOL)),
   instructionIf ordinary "For §172(b)(2), take a predecessor loss year ending on or before the acquirer loss year first.",
   instructionIf split "Use two part years for the §172(b)(2) computation.",
   dateIf split year.begins ++ dateIf split d,
   dateIf split (California.Statute.plusDays 1 d) ++ dateIf split year.ends,
   shareIf split ((total-after)*x.modifiedSection172bIncome) total ++
     shareIf split (after*x.modifiedSection172bIncome) total,
   instructionIf split "Pre-transfer part uses acquirer NOL years only.",
   instructionIf split "Post-transfer part uses §172 vintage ordering.",
   instructionIf ordinary "Keep accumulated and deficit accounts separately.",
   amountIf ordinary e.transferorAtClose.positive ++ amountIf ordinary e.transferorAtClose.deficit,
   instructionIf (ordinary && first) "Positive E&P and deficit at year end before later distributions, respectively." ++
     shareIf (ordinary && first) accounts.positive total ++ shareIf (ordinary && first) accounts.deficit total,
   amountIf inherit x.capitalCarry,
   dateIf effective year.ends,
   shareIf first (after*x.netCapitalBeforeCarry) total ++
     amountIf first (min x.capitalCarry (cap x.netCapitalBeforeCarry)),
   amountIf first (cap x.netCapitalBeforeCarry)]

def otherCarryRows (x : CarryFacts) : List Finding :=
  let c := x.closing
  let valid := eligibleCarryYear x
  let after := valid && subsequentDays c x.year > 0
  let ordinary := valid && !Reorg.formOnly (event381 c.via)
  let claims := fun (f : LaterClaim → Bool) => amountIf after ((x.laterClaims.filter f).map (·.amount)).sum
  let carry := instructionIf ordinary
  let inactive := instructionIf false "Preserved numbering."
  [carry (if x.differentAccounting then "Adopt the method or combination under the regulations."
     else "Continue predecessor accounting."),
   carry (if x.differentInventory then "Apply regulated inventory method selection." else "Continue the inventory basis."),
   amountIf ordinary ((x.oldAndNewDepreciableBasis.map (fun p => min p.1 p.2)).sum) ++
     carry "Continue §§167–168 on this basis portion.",
   inactive,
   carry "Continue §453 for acquired installment obligations.",
   carry "Continue bond premium or discount amortization for assumed bonds.",
   carry "Continue the predecessor's §616 development-expense election.",
   carry "Determine §404 plan deductions as the predecessor after transfer.",
   carry "Apply the predecessor's §111 benefit treatment to recoveries.",
   carry "Continue §1033 involuntary conversion treatment.",
   instructionIf after "Carry §564 dividend excess into years ending after transfer.",
   inactive,
   instructionIf (after && !x.laterClaims.isEmpty) "Analyze assumed obligations individually.",
   claims (·.assumedBeforeLiabilityArose),
   claims (fun a => a.assumedBeforeLiabilityArose && a.predecessorCouldDeduct),
   claims deductibleLater,
   amountIf ordinary x.deficiencyDividend547 ++ carry "Predecessor takes the §547 deduction on the acquirer's qualifying payment.",
   carry "Use the predecessor's extraction status under §613(c)(3).",
   amountIf ordinary (contributionCarry x) ++
     carry "Carry eligible excess from five predecessor years to years beginning after transfer, subject to §170(b)(2).",
   amountIf valid (inheritedInterest x false),
   inactive,
   carry "Subchapter L acquirers take the required predecessor insurance items under regulations.",
   amountIf ordinary x.deficiencyDividend860 ++ carry "Predecessor takes the §860 deduction on the qualifying payment.",
   amountIf valid c.items38.sum,amountIf valid c.items53.sum,
   carry "Take proper subchapter U items under the regulations."]

def stateNoInterest (x : CarryFacts) :=
  amountIf (eligibleCarryYear x) (inheritedInterest x true) ++
    instructionIf true "Exclude federal §381(c)(20) interest carryovers."
inductive SuccessionCase where
  | predecessor381 (x : CarryFacts)
  | transferYear23253 (x : SuccessionFacts) (bill : TransferBill)
  | substituted24471 (x : SuccessionFacts)
  | blocked244715 (x : CarryFacts)
  | blocked173225 (x : CarryFacts)
  deriving Repr, ToJson, FromJson
def predecessorPlan : SuccessionCase → Plan Effect
  | .predecessor381 x => ⟨"US:381",operatingCarryRows x ++ otherCarryRows x⟩
  | .transferYear23253 x b =>
      let r := inherits381 x
      let rule := r.join.bind (·.stateShortYearRule)
      ⟨"23253",[optionalDate (r.join.bind (·.forcedClose)) ++
        instructionIf rule.isSome (rule.getD "") ++ optionalAmount (regularOnClose x b) ++
        reviewIf (r.isNone || (rule.isSome && (regularOnClose x b).isNone))
          "Determine any forced closing, applicable short-year tax and minimum."]⟩
  | .substituted24471 x =>
      let r := inherits381 x
      ⟨"24471",[instructionIf r.join.isSome "Replace §38 and §53 with proper Part 11 credit items." ++
        optionalAmount (r.join.map (fun y => y.stateCredits.sum)) ++
        reviewIf r.isNone "Establish §381 succession."]⟩
  | .blocked244715 x => ⟨"24471.5",[stateNoInterest x]⟩
  | .blocked173225 x => ⟨"17322.5",[stateNoInterest x]⟩
abbrev predecessorItemsRule := readPlan predecessorPlan
theorem predecessorItems_cases (k : String) (q : SuccessionCase) (r : Judgments Effect) :
    resolve (predecessorItemsRule k) q = some r ↔ permits (predecessorItemsRule k) q r :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
