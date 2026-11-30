import TaxLaw.IssuerInstallmentLedger
import TaxLaw.WhollyOwnedBranch

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open Payments (Four)
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure BankEstimate where
  articleThree : Bool
  disclosedNetOnPriorReturn : Nat
  minimum : Nat
  deriving FromJson, ToJson, Repr
def due19021 (x : BankEstimate) :=
  if x.articleThree then some (max x.minimum
    (EnterpriseLaw.onIncome x.disclosedNetOnPriorReturn (EnterpriseLaw.regularBps true))) else none

def addPayments (p q : Four) := byQuarter (fun k => Advance.part p k + Advance.part q k)
def yearAmounts (p : Four) (apply : Bool) : Finding :=
  centsIf apply p.first ++ centsIf apply p.second ++ centsIf apply p.third ++ centsIf apply p.last
def readStamp (s : Nat) := Date.mk (s/10000) (s/100%100) (s%100)
def qsubTaxDue (x : SubSLaw.Branch) : Option (Nat × Nat) := do
  let w ← SubSLaw.inParent true x
  guard (w.statusFollowsFederal && (readStamp x.firstQ).valid && (readStamp x.throughQ).valid &&
    x.caEntries.all (fun s => (readStamp s).valid) && x.lastDaysIfAllCeased.all (fun ends =>
      (readStamp ends.1).valid && (readStamp ends.2).valid &&
      x.caEntries.any (fun first => first ≤ max ends.1 ends.2)))
  let first := max x.firstQ (x.caEntries.min?.getD x.firstQ)
  return (if w.parentAnnual == 0 then 1 else (readStamp first).month,w.parentAnnual)
structure CaliforniaEstimate where
  subjectPart11Or23731 : Bool
  -- Already includes all applicable credits, AMT, excess passive
  -- income or built-in gains tax and recapture. Excludes QSub fees.
  netLiabilityBeforeSubs : Nat
  parentMinimum : Nat
  firstExcessMonth : Nat
  verifiedSubsIncludingLaterAcquisitions : List (Nat × SubSLaw.Branch) := []
  deriving FromJson, ToJson, Repr
def subAnnualFees (x : CaliforniaEstimate) : Option (List (Nat × Nat)) := do
  guard x.subjectPart11Or23731
  let ids := x.verifiedSubsIncludingLaterAcquisitions.map Prod.fst
  guard (ids.eraseDups.length == ids.length)
  x.verifiedSubsIncludingLaterAcquisitions.mapM (fun s => qsubTaxDue s.2)
def part11Estimate (x : CaliforniaEstimate) : Option Nat :=
  (subAnnualFees x).map (fun fees => Advance.estimatedState
    ⟨true,x.netLiabilityBeforeSubs,fees.map Prod.snd,x.parentMinimum⟩)
def splitSubFees (x : CaliforniaEstimate) : Option Four := do
  let fees ← subAnnualFees x
  guard (fees.all (fun f => (Advance.phase f.1).isSome))
  return byQuarter fun k =>
    ((fees.filter (fun f => Advance.phase f.1 == some (statutoryDay true .ordinary k).month)).map Prod.snd).sum

-- A later QSub contributes its full annual tax at its next
-- installment, including September even when the parent owes zero
-- there. This calculation holds the estimated parent tax fixed.
def payable19025 (x : CaliforniaEstimate) : Option Four := do
  let fees ← splitSubFees x
  let first := max x.netLiabilityBeforeSubs x.parentMinimum + fees.first
  guard (x.firstExcessMonth ≥ 1 && x.firstExcessMonth ≤ 12 &&
     (fees.first == 0 || x.firstExcessMonth ≤ 3))
  let p ← Advance.stateDates first x.parentMinimum fees.first x.firstExcessMonth
  let extra := 100*x.parentMinimum-p.first
  let shifted := olderFirst p extra
  let installments := {shifted with first := shifted.first+extra}
  return addPayments installments ⟨0,100*fees.second,100*fees.third,100*fees.last⟩
def payableRows (x : CaliforniaEstimate) : List Finding :=
  let p := payable19025 x
  let fee := splitSubFees x
  let flat := x.netLiabilityBeforeSubs ≤ x.parentMinimum && (fee.map (·.first)).getD 0 == 0
  let later := fee.any (fun s => s.second+s.third+s.last > 0)
  [centsIf (flat && p.isSome) ((p.map (·.first)).getD 0) ++
     reviewIf (x.subjectPart11Or23731 && p.isNone) "Check QSub dates, unique identifiers, final-month events and revised estimates.",
   instructionIf (p.isSome && (!flat || later)) "Apply the installment table.",
   yearAmounts (p.getD zeroPayments) p.isSome ++
     instructionIf p.isSome "Installments on the 15th of April, June, September and December. Timely through June 16 in 2025.",
   yearAmounts (byQuarter (fun k => if k = 0 then 0 else 100*Advance.part (fee.getD zeroPayments) k)) later,
   instructionIf x.subjectPart11Or23731 "Special 2009 changes were limited to that year.",
   instructionIf x.subjectPart11Or23731 "Post-2009 schedule applies to 2025."]

structure EstimateRevision where
  paidOne19025b : Bool
  previouslyRequiredCents : Nat
  wouldHaveBeenRequiredCents : Nat
  wouldBeRemainingCents : List Nat
  deriving Repr, FromJson, ToJson
def revisedPayments (x : EstimateRevision) : Option (List (Int × Nat)) :=
  if x.paidOne19025b && x.wouldBeRemainingCents.length ≤ 3 then
    some (Advance.revised ⟨true,x.previouslyRequiredCents,x.wouldHaveBeenRequiredCents,
      x.wouldBeRemainingCents.map Int.ofNat⟩)
  else none
def revisedRows (x : EstimateRevision) : List Finding :=
  let v := revisedPayments x
  let remaining := v.any (fun a => !a.isEmpty)
  let delta := (x.wouldHaveBeenRequiredCents:Int)-x.previouslyRequiredCents
  let next := fun (i : Nat) =>
    let t := v.bind (fun a => a[i]?)
    let amount := t.getD (0,1)
    shareIf (t.isSome && amount.1 ≥ 0) amount.1.toNat (100*amount.2) ++
      reviewIf (t.isSome && amount.1 < 0) s!"Negative revised installment {amount.1}/{amount.2} cents. Check excess credit."
  [next 0 ++ next 1 ++ next 2 ++ reviewIf (x.paidOne19025b && v.isNone) "Check the count of remaining installments.",
   instructionIf remaining s!"Each remaining installment changes by {delta}/{x.wouldBeRemainingCents.length} cents.",
   centsIf remaining x.previouslyRequiredCents,centsIf remaining x.wouldHaveBeenRequiredCents,
   instructionIf v.isSome s!"{x.wouldBeRemainingCents.length} installments remain on or after the revision date."]

-- Initial calendar short periods ending December 31. The FTB table
-- uses cutoff dates, rather than the first-excess-month test.
def calendarShortPhase (s : Date) : Option Nat :=
  if !s.valid2025 then none else
    some (if s.stamp ≤ 20250116 then 4 else if s.stamp ≤ 20250316 then 6
      else if s.stamp ≤ 20250615 then 9 else if s.stamp ≤ 20250915 then 12 else 0)
structure InitialInstallments where
  first : Date
  last : Date
  taxForShortYear : Nat
  minimumIncludingSubsAtStart : Nat
  noLaterChanges : Bool
  deriving FromJson, ToJson, Repr
def initialPayments (x : InitialInstallments) : Option Four := do
  guard (x.first.stamp > 20250101 && x.last == EnterpriseLaw.calendar25.ends && x.noLaterChanges &&
    x.minimumIncludingSubsAtStart ≤ x.taxForShortYear)
  let a ← calendarShortPhase x.first
  let annual := 100*x.taxForShortYear
  let start := fun share => max (100*x.minimumIncludingSubsAtStart) (share*x.taxForShortYear)
  return match a with
    | 4 => Advance.ordinary true x.taxForShortYear x.minimumIncludingSubsAtStart
    | 6 => ⟨0,start 60,0,annual-start 60⟩
    | 9 => ⟨0,0,start 70,annual-start 70⟩
    | 12 => ⟨0,0,0,annual⟩
    | _ => zeroPayments
def initialDetails (x : InitialInstallments) : Finding :=
  let v := initialPayments x
  yearAmounts (v.getD zeroPayments) v.isSome ++
    reviewIf v.isNone "Apply FTB regulations for this short year. Check initial year, changes and minimum."
inductive StateEstimateCase where
  | bank19021 (x : BankEstimate) | amount19023 (x : CaliforniaEstimate) | dates19025 (x : CaliforniaEstimate)
  | revise19026 (x : EstimateRevision) | initial19027 (x : InitialInstallments) | penalty19150 (x : InitialInstallments)
  deriving Repr, FromJson, ToJson
def stateEstimatePlan : StateEstimateCase → Plan Effect
  | .bank19021 x => ⟨"19021",[optionalAmount (due19021 x) ++ dateIf x.articleThree ⟨2025,3,15⟩ ++
      dateIf x.articleThree ⟨2025,3,17⟩]⟩
  | .amount19023 x => ⟨"19023",[optionalAmount (part11Estimate x) ++
      reviewIf (x.subjectPart11Or23731 && (part11Estimate x).isNone) "Confirm taxable QSub periods and ownership."]⟩
  | .dates19025 x => ⟨"19025",payableRows x⟩
  | .revise19026 x => ⟨"19026",revisedRows x⟩
  | .initial19027 x => ⟨"19027",[initialDetails x]⟩
  | .penalty19150 x => ⟨"19150",[initialDetails x ++
       instructionIf (initialPayments x).isSome "Apply the short-period penalty regulations to these installments."]⟩
abbrev stateCompanyEstimatesRule := readPlan stateEstimatePlan
theorem stateCompanyEstimates_cases (k : String) (q : StateEstimateCase) (v : Judgments Effect) :
    resolve (stateCompanyEstimatesRule k) q = some v ↔ permits (stateCompanyEstimatesRule k) q v :=
  prescribed_effect _ _ _

def newlyOwned (month : Nat) : CaliforniaEstimate :=
  let b := {SubSLaw.oldBranch 20260101 with firstQ := 20250016+100*month,lastDaysIfAllCeased := none}
  ⟨true,1500,800,1,[(1,b)]⟩
def septemberStart (day : Nat) : InitialInstallments :=
  ⟨⟨2025,9,day⟩,⟨2025,12,31⟩,1500,0,true⟩
def increasedAnnual : EstimateRevision := ⟨true,210000,252000,[0,108000]⟩
theorem qsub_restores_september_payment :
    part11Estimate (newlyOwned 6) = some 2300 ∧
    payable19025 (newlyOwned 5) = some ⟨80000,105000,0,45000⟩ ∧
    payable19025 (newlyOwned 6) = some ⟨80000,25000,80000,45000⟩ ∧
    payable19025 (newlyOwned 12) = none ∧ part11Estimate (newlyOwned 12) = some 2300 := by decide +kernel
theorem start_and_amendment :
    initialPayments (septemberStart 15) = some ⟨0,0,0,150000⟩ ∧
    initialPayments (septemberStart 16) = some zeroPayments ∧
    revisedPayments increasedAnnual = some [(42000,2),(258000,2)] := by decide +kernel
end TaxLaw.CorporateEarningsLaw
