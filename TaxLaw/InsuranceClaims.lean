import TaxLaw.InsurancePeriod
namespace TaxLaw.Rebuilding
open Lean
open California
-- Limited to separate nonloss items. Other fire settlements,
-- inventory, payments previously deducted, disputed recoveries,
-- multiple gain years and overlapping state/federal relief are
-- outside this ledger.
def withinScope (p : Policy) :=
  p.confirmedMainResidenceInsuranceOnlyEqualRegularAndAMTBases &&
  p.confirmedOnlyConversion2025GainCompleteReplacementPlanNoExtensions &&
  p.destroyed.valid2025 &&
  (p.federalDisasterAreaAndDamageFromThatEvent ||
    (p.mainHomeOwner.isSome && p.scheduledItems.isEmpty && p.unscheduledPersonalPayments == 0)) &&
  (insured p).all noShortfall && p.scheduledItems.all (·.directToMortgageHolder == 0) &&
  (p.unscheduledPersonalPayments == 0 || !p.reinvestment.any Purchase.acquiredFromRelated) &&
  p.reinvestment.all (fun b => b.actualCost > 0 && b.purchasedOrBuiltBy.valid &&
       (!b.relatedAcquisitionFromUnrelatedWithinWindow || b.acquiredFromRelated)) &&
  pool p+p.unscheduledPersonalPayments > 0

def ownerScope (p : Policy) (o : Owner) :=
  let s := asSale p.destroyed o
  (o.previousExclusionMonths > 0) &&
  (s.ownedInWindow ≥ 24 || (o.acquired.day == p.destroyed.day && s.ownedInWindow > 0)) &&
  (Home.validate s (if o.jointWithIdenticalOwnershipUseAndEligibility then .mfj else .single)).toOption.isSome

structure Statement where
  owner : Bool
  completePlanIncludingLaterYear : Bool
  grossInsurance : Nat
  paidDirectToCreditor : Nat
  unscheduledProceedsWithNoRecognizedGain : Nat
  lastDateWithoutExtension : Date
  federal : Settlement
  california : Settlement
  deriving Repr, ToJson, DecidableEq

def statements (p : Policy) : Statement :=
  ⟨p.mainHomeOwner.isSome,p.reinvestment.any (fun b => b.purchasedOrBuiltBy.year > 2025),
   pool p+p.unscheduledPersonalPayments,
   ((insured p).map Recovery.directToMortgageHolder).sum,p.unscheduledPersonalPayments,
   lastDay p,settle false p,settle true p⟩

def insurance (p : Policy) : Except String Statement :=
  if withinScope p && p.mainHomeOwner.all (ownerScope p) then .ok (statements p)
  else .error "Verify coverage, direct payments, timing and complete purchases. Exclude other compensation, losses, rental/business uses, unequal joint tests, other conversions and invalid elections."

theorem creditor_paid (p : Policy) :
    let r := statements p
    r.grossInsurance = ((insured p).map Recovery.toClaimant).sum +
      r.paidDirectToCreditor + r.unscheduledProceedsWithNoRecognizedGain := by
  have h : ∀ rs : List Recovery, (rs.map realized).sum =
      (rs.map Recovery.toClaimant).sum+(rs.map Recovery.directToMortgageHolder).sum := by
    intro rs; induction rs with
    | nil => rfl
    | cons a tail ih => simp only [List.map_cons,List.sum_cons,ih]; unfold realized; omega
  simp [statements,pool,h]

theorem scheduled_only (p : Policy) (r : Statement) (ok : insurance p = .ok r)
    (has : 0 < p.unscheduledPersonalPayments ∨ p.scheduledItems ≠ [] ∨ p.mainHomeOwner = none) :
    p.federalDisasterAreaAndDamageFromThatEvent ∧
    r.unscheduledProceedsWithNoRecognizedGain+r.federal.pooled.grossRealized = r.grossInsurance ∧
    r.lastDateWithoutExtension = ⟨2029,12,31⟩ := by
  unfold insurance at ok
  split at ok <;> try contradiction
  rename_i c
  have z : p.federalDisasterAreaAndDamageFromThatEvent := by
    simp [withinScope] at c; grind
  rw [←Except.ok.inj ok]
  simp [statements,settle,proceeds,lastDay,z,Nat.add_comm]

def policy (joint : Bool) : Policy :=
  ⟨⟨2025,1,8⟩,some ⟨⟨2018,1,8⟩,⟨840000,60000,200000,200000⟩,48,0,joint,false,false⟩,
   true,0,[],[⟨⟨2025,9,15⟩,.replacementHome,460000,true,false,false⟩],true,none,true,true⟩

-- Amounts, residence and scheduled property from Pub. 547.
-- The cost bases, election out of §121 and purchase allocations
-- are illustrative additions to test the pooling and deadlines.
def stamps (renter : Bool) (added := 0) : Policy :=
  let h := (policy false).mainHomeOwner.map (fun o =>
    {o with coverage := ⟨200000,0,110000,110000⟩,electedOut121Federal := true})
  let home : Purchase := ⟨⟨2029,12,31⟩,.replacementHome,190000,true,false,false⟩
  let items : Purchase :=
    ⟨⟨2029,12,31⟩,.replacementContents,(if renter then 10000 else 20000)+added,true,false,false⟩
  {policy false with
    mainHomeOwner := if renter then none else h,
    unscheduledPersonalPayments := 25000,scheduledItems := [⟨5000,0,1200,1200⟩,⟨10000,0,1700,1700⟩],
    reinvestment := if renter then [items] else [home,items]}

theorem publication547 :
    pool (stamps false) = 215000 ∧
    (settle false (stamps false)).pooled.currentlyRecognized = 5000 ∧
    (settle false (stamps false 5000)).pooled.currentlyRecognized = 0 ∧
    pool (stamps true) = 15000 := by decide +kernel
end TaxLaw.Rebuilding
