import TaxLaw.InventoryAdoption

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive Shortage where | energyOrder | energyRequest | embargo | boycott | majorForeignInterruption | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure Restoration where
  interruption : Shortage
  consultationCompleted : Bool
  classReplacementsBlockedOrDifficult : Bool
  reliefNecessaryForClass : Bool
  classAndDatesInPublishedNotice : Bool
  replacementYears : Nat
  supersedingNoticeYears : Option Nat
  directPrimaryCauseAccepted : Bool
  method472 : Bool
  validElection : Bool
  liquidationYear : Nat
  openingQuantity : Nat
  closingQuantity : Nat
  previouslyReplaced : Nat
  /-- Remaining units and their liquidation-year costs, in the order replaced. -/
  target : List Accounts.Layer
  currentYear : Nat
  moreRecentUnfilledUnitsIncludingUnqualified : Nat
  /-- Only the net increase at close, in order of acquisition. -/
  netIncrease : List Accounts.Layer
  acquisitionOrderAndAllCostsVerified : Bool
  assessmentOrRefundBarred : Bool
  compromise7122 : Bool
  mailedOrFiledWithinReplacementLimit : Bool
  deriving Repr, ToJson, FromJson

def shortageFindings (r : Restoration) :=
  r.interruption != .other && r.consultationCompleted &&
    r.classReplacementsBlockedOrDifficult && r.reliefNecessaryForClass
def qualifiedDraw (r : Restoration) :=
  r.openingQuantity > r.closingQuantity && r.directPrimaryCauseAccepted &&
  shortageFindings r && r.classAndDatesInPublishedNotice
def noticeYears (r : Restoration) := r.supersedingNoticeYears.getD r.replacementYears
def restorationYear (r : Restoration) :=
  let elapsed := r.currentYear - r.liquidationYear
  elapsed > 0 && elapsed ≤ min 3 (noticeYears r) && !r.target.isEmpty
def unitsIn (ls : List Accounts.Layer) := (ls.map Accounts.Layer.quantity).sum
def tracedUnits (r : Restoration) :=
  r.acquisitionOrderAndAllCostsVerified &&
  unitsIn r.target + r.previouslyReplaced == r.openingQuantity - r.closingQuantity &&
  (r.target ++ r.netIncrease).all (fun v => v.quantity != 0)
def replacementQuantity (r : Restoration) :=
  min (unitsIn r.target) (unitsIn r.netIncrease - r.moreRecentUnfilledUnitsIncludingUnqualified)

theorem priority_newest (r : Restoration) (h : unitsIn r.netIncrease ≤ r.moreRecentUnfilledUnitsIncludingUnqualified) :
    replacementQuantity r = 0 := by
  simp [replacementQuantity,Nat.sub_eq_zero_of_le h]
theorem quantity_capped (r : Restoration) : replacementQuantity r ≤ unitsIn r.target := Nat.min_le_left _ _

def restoreCost (r : Restoration) : Accounts.Liquidation :=
  let n := replacementQuantity r
  let skip := r.moreRecentUnfilledUnitsIncludingUnqualified
  ⟨r.method472 && qualifiedDraw r && r.validElection,tracedUnits r && n > 0,
   r.currentYear - r.liquidationYear,noticeYears r,Accounts.keepOldest r.target n,
   Accounts.keepOldest r.netIncrease (skip+n) - Accounts.keepOldest r.netIncrease skip⟩

def shortageEligible (r : Restoration) :=
  let c := restoreCost r
  c.electionApprovedInterruption && restorationYear r && c.replacementInClosingStockLatestFirst
def reopenShortage (r : Restoration) :=
  shortageEligible r && (Accounts.replaceItem (restoreCost r)).1 != 0 &&
  r.assessmentOrRefundBarred && !r.compromise7122 && r.mailedOrFiledWithinReplacementLimit

theorem restoration_conserves_cost (r : Restoration) :
    (Accounts.replaceItem (restoreCost r)).1 + (restoreCost r).totalCostOfReplacement =
    (Accounts.replaceItem (restoreCost r)).2 := by
  simp [Accounts.replaceItem]
theorem binding_compromise (r : Restoration) (h : r.compromise7122) :
    reopenShortage r = false := by simp [reopenShortage,h]

def shortageRows (r : Restoration) : List EstimateLine :=
  let c := restoreCost r
  let election := c.electionApprovedInterruption
  let ok := shortageEligible r
  let ordered := tracedUnits r && restorationYear r
  let delta := (Accounts.replaceItem c).1
  let adjust := ok && delta != 0
  let energy := r.interruption == .energyOrder || r.interruption == .energyRequest
  let trade := r.interruption != .other && !energy
  let publish := shortageFindings r
  [taxLine election "Liquidation-year adjustment.",
   taxLine (r.method472 && qualifiedDraw r) "Qualified LIFO liquidation.",
   taxLine election "Election applies.",
   [clause ok False (.signedDollars delta)],
   numbers ok (replacementQuantity r) ++ missingEstimate (!tracedUnits r) "Verify unfilled newer liquidations and all remaining layers.",
   baseLine (ok && delta < 0) (-delta).toNat,
   baseLine ok c.totalCostOfReplacement, baseLine ok c.previousCostForReplaced,
   baseLine (ok && delta > 0) delta.toNat,
   baseLine ok c.previousCostForReplaced, baseLine ok c.totalCostOfReplacement,
   taxLine election "Apply interruption and replacement definitions.",
   taxLine (qualifiedDraw r) "Qualified liquidation.",
   numbers (r.openingQuantity > r.closingQuantity) (r.openingQuantity - r.closingQuantity),
   taxLine r.directPrimaryCauseAccepted "Direct primary cause accepted.",
   taxLine (publish && r.classAndDatesInPublishedNotice) "Notice covers this interruption, class and period.",
   taxLine publish "Secretary's findings after consultation.",
   taxLine (energy || trade) "Covered cause.",
   taxLine energy "Department of Energy supply order or request.",
   taxLine trade "Major foreign trade interruption.",
   taxLine r.classReplacementsBlockedOrDifficult "Replenishment difficult or impossible.",
   taxLine r.reliefNecessaryForClass "Relief necessary for this class.",
   taxLine publish "Publish the findings and dates in the Federal Register.",
   taxLine election "Test the relevant years.",
   numbers election r.liquidationYear,
   numbers (election && restorationYear r) r.currentYear,
   numbers election (min 3 (noticeYears r)), numbers election 3,
   numbers election (noticeYears r),
   numbers (election && r.supersedingNoticeYears.isSome) (noticeYears r),
   taxLine r.method472 "LIFO under §472.",
   taxLine r.validElection "Form, timing and conditions of election satisfied.",
   taxLine election "Irrevocably bind all affected determinations.",
   taxLine ordered "Trace the closing increase.",
   numbers ordered (replacementQuantity r) ++
     taxLine ordered "Assign acquisitions first to newer liquidations, including unqualified shortages.",
   baseLine ok (Accounts.replaceItem c).2,
   taxLine adjust "Limitation periods for the resulting tax change.",
   [clause adjust False (.signedDollars delta)],
   taxUnless (adjust && r.assessmentOrRefundBarred) r.compromise7122 "Replacement-year deadline may reopen the tax adjustment.",
   taxLine (reopenShortage r) "Permit timely assessment, credit or refund.",
   numbers adjust r.currentYear ++ taxLine adjust "Use replacement year for interest only.",
   taxLine true "Coordinate with §472 regulations."]

def interruptionCase : Restoration :=
  ⟨.embargo,true,true,true,true,3,some 2,true,true,true,2023,150,100,10,
   [⟨40,800⟩],2025,8,[⟨10,300⟩,⟨20,520⟩],true,true,false,true⟩
theorem partial_replenishment :
    replacementQuantity interruptionCase = 22 ∧
    Accounts.replaceItem (restoreCost interruptionCase) = (-140,440) ∧
    reopenShortage interruptionCase = true ∧
    shortageEligible {interruptionCase with currentYear := 2026} = false := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
