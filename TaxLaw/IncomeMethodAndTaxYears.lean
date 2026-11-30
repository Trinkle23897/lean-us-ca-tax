import TaxLaw.RegulatedIncomeAdjustments
import TaxLaw.ElectedPeriod

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California AnnualTaxLaw EntityIncomeLaw

def yearElectionRules (x : Accounts.Payment) : List Finding :=
  let b := x.choice
  let result := Accounts.payment x
  let e := result.federal
  let valid := Accounts.properForm x
  let ok := valid && e.allowed
  let rule := instructionIf true
  [instructionIf (ok && !x.terminating) "Elect different year." ++ reviewIf (!valid) "Confirm statutory months, group and base payments.",
   countIf valid e.defers,
   countIf (valid && b.priorDeferralMonths.isSome) (min 3 (b.priorDeferralMonths.getD 3)),
   countIf valid 3,
   countIf b.priorDeferralMonths.isSome (b.priorDeferralMonths.getD 0),
   rule "First post-1986 year could retain last 1986 year.",
   rule "Count months from elected start through first required close.",
   countIf valid (b.proposedMonth%12+1),
   countIf valid b.requiredMonth,
   instructionIf ok "Consequences depend on entity.",
   centsIf (ok && e.requiredForm) result.extraCents ++ centsIf (ok && e.requiredForm) result.refundCents,
   instructionIf (ok && e.limit280H) "Limit personal service deductions under §280H.",
   rule "Elect at entity level.",
   instructionIf (ok && !x.terminating) "Continue until change or termination. Return to required year without consent.",
   instructionIf (x.terminating || b.electionTerminatedPreviously) "Bar further election.",
   rule "Test tier rule.",
   instructionIf (b.tiered && !b.tierAllSameYearPartnershipsOrS) "Election unavailable.",
   instructionIf (b.tiered && !b.tierAllSameYearPartnershipsOrS) "Terminate on entering prohibited tier.",
   instructionIf (b.tiered && b.tierAllSameYearPartnershipsOrS) "Same-year partnerships and S corporations excepted.",
   rule "Disregard business-purpose years under §§706(b),1378,441(i).",
   rule "Personal service under §441(i)(2).",
   rule "Apply Treasury implementation and anti-avoidance regulations."]

def federalMethodChoice := regularBookRules false

structure ChangingBooks where
  amounts : Accounts.Correction
  taxes : Accounts.Ceiling
  compelledBy447or448 : Bool := false
  sOn20171221 : Bool := false
  revocationFiled : Option Date := none
  identicalOwnersAndProportions : Bool := false
  deriving Repr, ToJson, FromJson

def transitionFromS (p : ChangingBooks) :=
  p.sOn20171221 && p.identicalOwnersAndProportions &&
    p.revocationFiled.any (fun d => d.valid && 20171222 ≤ d.stamp && d.stamp < 20191222)

def adjustmentForBooks (p : ChangingBooks) : Accounts.Correction :=
  { p.amounts with
    revocationEligible := transitionFromS p,
    taxpayerInitiated := p.amounts.taxpayerInitiated || p.compelledBy447or448 }

def taxOnChangedBooks (p : ChangingBooks) : List Finding :=
  let a := adjustmentForBooks p
  let q := p.taxes
  let r := correctiveAmounts false a
  let (total,years) := r.getD (0,1)
  let change := r.isSome
  let large := change && q.incomeIncrease > 3000
  let rule := instructionIf change
  [amountIf change (Accounts.limited q) ++ reviewIf (a.differentMethod && !change) "Establish adjustment period and counterfactual taxes including losses.",
   instructionIf a.differentMethod "Compare prior year method.",
   balanceIf change total ++ balanceIf (change && a.taxpayerInitiated) a.preStatuteAmount,
   instructionIf (large && q.priorTwoSameMethod) "Compare three-year tax ceiling.",
   instructionIf q.priorTwoSameMethod "Old method during prior two years.",
   amountIf large q.incomeIncrease,
   amountIf (large && q.priorTwoSameMethod) q.spreadingIncrease ++ shareIf (large && q.priorTwoSameMethod) q.incomeIncrease 3,
   instructionIf large "Test reconstruction alternative.",
   amountIf large q.incomeIncrease,
   countIf large q.consecutiveReconstructedYears,
   amountIf (large && q.consecutiveReconstructedYears > 0) q.changesWithResidual,
   rule "Compute taxes across affected years.",
   rule "Include changes from §172 loss and §1212 capital loss outside allocated years.",
   rule "For barred years use §1314(a) previously determined tax.",
   countIf change years,
   ratableAdjustment (change && a.revocationEligible && a.attributableToRevocation) total 6,
   instructionIf a.revocationEligible "Eligible terminated S corporation.",
   rule "Apply S status and revocation requirements together.",
   instructionIf p.sOn20171221 "S status immediately before TCJA.",
   optionalDate p.revocationFiled,
   instructionIf p.identicalOwnersAndProportions "Same ownership and proportions at enactment and revocation."]

def corporationChangesBooks (day : Nat) : ChangingBooks :=
  { amounts := ⟨true,true,3000000,0,4,false,true⟩, taxes := ⟨500000,105000,true,104000,4,101000⟩,
    sOn20171221 := true, revocationFiled := some ⟨2019,12,day⟩, identicalOwnersAndProportions := true }

theorem six_year_s_transition_is_federal_only :
    (correctiveAmounts false (adjustmentForBooks (corporationChangesBooks 21))).map (·.2) = some 6 ∧
    (correctiveAmounts true (adjustmentForBooks (corporationChangesBooks 21))).map (·.2) = some 4 ∧
    (correctiveAmounts false (adjustmentForBooks (corporationChangesBooks 22))).map (·.2) = some 4 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
