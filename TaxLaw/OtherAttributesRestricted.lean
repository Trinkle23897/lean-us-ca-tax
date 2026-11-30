import TaxLaw.CreditsAfterOwnershipChange
import TaxLaw.CrossCompanyLosses

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def creditAmount383 (x : Option SpentCapacity) (f : SpentCapacity → Nat) :=
  shareIf x.isSome ((x.map f).getD 0) 10000
def creditResult383 (out : Option (Option SpentCapacity)) : Finding :=
  let r := out.join
  reviewIf out.isNone "Check independent limits, recognized losses, change-year allocation and tax schedule." ++
    instructionIf (out.isSome && r.isNone) "No credit ceiling from this change." ++
    instructionIf r.isSome "Remaining tax capacity after foreign taxes, then unused income limit after all credits." ++
    creditAmount383 r (fun y => y.creditCeilingUnits-y.allowedCreditUnits.foreign) ++
    shareIf r.isSome ((r.map (·.limitationCarryNumerator)).getD 0) ((r.map (·.rateBasisPoints)).getD 0)
def creditRows383 (x : CreditCase383) : List Finding :=
  let active := annualCreditUse x false
  let r := active.join
  [creditResult383 active,
   amountIf r.isSome (x.credits.business+x.credits.minimum),
   creditAmount383 r (·.allowedCreditUnits.business),
   creditAmount383 r (·.allowedCreditUnits.minimum),
   optionalAmount (r.map (fun a => capitalPriority a.deductions)) ++
     optionalAmount (r.map (fun a => a.limitation-capitalPriority a.deductions)),
   creditAmount383 r (·.allowedCreditUnits.foreign),
   instructionIf (r.isSome && beforeDays382 x.change > 0)
     "Use the same ratable or books-closed allocation for change-year losses, foreign taxes and credits.",
   instructionIf r.isSome "Use §382 definitions as adjusted to cover losses and credits."]

def crossedDispositionRows (x : AcquisitionYear) : List Finding :=
  let a := x.involved
  let buy := computed384 x
  let r := x.recognition
  let common := commonThroughPurchase a
  let covered := buy.any (·.acquiredControl1504orReorgACD)
  let byStock := match a.path with | .stock .. => true | .assets .. => false
  let group := covered && common == some true
  let gain := covered && unrealizedGain r.position > 0
  let recognition := gain && recognitionYear a.day x.year
  let binds := recognition && !group && !a.ownLossAfterAffiliatedAggregation
  let protectedIncome := x.totalIncome-(capacity384 x).getD x.totalIncome
  let ins := instructionIf recognition
  let gainSale := itemSum r a.day x.year true
  let first := commonStart a
  [instructionIf covered "Acquisition within §384." ++
     reviewIf buy.isNone "Check acquisition route, affiliation, dates and both companies' built-in items.",
   instructionIf (covered && byStock) "Control acquired directly or through other companies.",
   instructionIf (covered && !byStock) "Asset transfer in A, C or D.",
   amountIf gain (unrealizedGain r.position),
   instructionIf binds "Income protected from the other corporation's preacquisition losses." ++
     amountIf binds protectedIncome ++ optionalAmount (capacity384 x),
   instructionIf group "Common control removes this bar.",
   instructionIf covered "Use the modified §1563(a) group.",
   instructionIf covered "Substitute strictly over 50% for at least 80%.",
   instructionIf covered "Require both voting power and value.",
   instructionIf covered "Omit §1563(a)(4).",
   dateIf covered first ++ dateIf covered a.day,
   instructionIf covered "Apply §384 definitions.",
   amountIf recognition (gainSale .gain+gainSale .election338),
   ins "Remove dispositions proved to concern assets not held on acquisition.",
   ins "Remove the proved excess over acquisition-date appreciation.",
   ins "Use acquisition-date market value.",
   ins "Subtract adjusted basis on acquisition.",
   amountIf recognition (gainSale .earlierIncome),
   amountIf recognition (builtInIncrease r a.day x.year true),
   amountIf recognition (unrealizedGain r.position),
   amountIf recognition r.prior384GainsOtherwiseOffset,
   dateIf covered a.day,
   dateIf (covered && byStock) a.day,
   dateIf (covered && !byStock) a.day]
def crossedLossRows (x : AcquisitionYear) : List Finding :=
  let p := x.involved
  let y := computed384 x
  let active := y.any (·.acquiredControl1504orReorgACD)
  let use := (capacity384 x).getD x.totalIncome
  let protectedIncome := x.totalIncome-use
  let restricted := active && protectedIncome > 0
  let amount := amountIf active
  let instr := instructionIf active
  let order := instructionIf restricted
  [amount (preacquisitionTotal x),
   amount x.earlierCarry,amount (earlierCurrentLoss x),
   shareIf (active && x.acquisitionLossThroughDateByRule.isNone)
     ((civilDay p.day+1-civilDay x.year.begins)*x.lossDuringAcquisitionYear) (calendarDays381 x.year),
   amount (accumulatedLoss384 x),
   amount (unrealizedGain x.recognition.position),
   instr "For a control purchase require §1504(a)(2) vote and value.",
   instr "Outside the common-control test, aggregate immediately pre-acquisition affiliates as prescribed.",
   instr "Include predecessors and successors.",
   instr "Use §382(h) net and recognized loss and recognition-period concepts at the acquisition date.",
   instructionIf (restricted && x.capitalLossOrExcessCredit) "Apply analogous restrictions to capital losses and excess credits.",
   amountIf restricted protectedIncome ++ order "Exclude the protected income in computing later carryovers.",
   order "Order losses from the same year.",
   amountIf restricted (preacquisitionTotal x),
   amountIf restricted (x.lossDuringAcquisitionYear-earlierCurrentLoss x),
   amountIf restricted (min (preacquisitionTotal x) use) ++ order "Use limited losses first, subject to other limits.",
   instructionIf true "Treasury must issue implementing and anti-circumvention rules.",
   instr "Apply rules preventing circumvention through other provisions, including partnerships.",
   instr "Apply rules preventing circumvention through capital contributions."]

inductive OtherCarryQuestion where
  | excess383 (x : CreditCase383)
  | crossed384 (x : AcquisitionYear)
  | local24481 (x : CreditCase383) (k : EntityIncomeLaw.CreditType)
  deriving Repr, ToJson, FromJson
def restrictedAttributesPlan : OtherCarryQuestion → Plan Effect
  | .excess383 x => ⟨"US:383",creditRows383 x⟩
  | .crossed384 x => ⟨"US:384",crossedDispositionRows x ++ crossedLossRows x⟩
  | .local24481 x k =>
      let yes := EntityIncomeLaw.stateSection383 k
      let result := annualCreditUse x true
      let source := if k == .chapter3_5 then CreditDemands.business else CreditDemands.minimum
      ⟨"24481",[instructionIf yes "Apply §383 to Chapter 3.5 and §23453." ++
         (if yes then creditResult383 result ++ creditAmount383 result.join (fun r => source r.allowedCreditUnits)
          else instructionIf true "Outside these substituted credits.")]⟩
abbrev limitedCreditsAndGainsRule := readPlan restrictedAttributesPlan
theorem limitedCreditsAndGains_cases (k : String) (q : OtherCarryQuestion) (r : Judgments Effect) :
    resolve (limitedCreditsAndGainsRule k) q = some r ↔ permits (limitedCreditsAndGainsRule k) q r :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
