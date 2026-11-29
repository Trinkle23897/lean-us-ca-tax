import TaxLaw.FilingDuty

namespace TaxLaw.Returns
open Lean SourceReading

/-! FTB Publication 1067 (2025), pp. 2–6. Each row represents the
    same individual on one group return. Annual California income
    must be checked across groups before tax is computed by group. -/
inductive GroupKind where
  | partnershipSOrLLC | director | alienService
  deriving DecidableEq, ToJson, FromJson, Repr

structure GroupItem where
  kind : GroupKind
  caIncome : Nat
  qualifyingEarnedDeduction : Nat
  certifiedNoOtherEarnedIncome : Bool
  entityCredit : Nat
  credit19002 : Nat
  alienHasTaxNumber : Bool
  deriving ToJson, FromJson, Repr

def share (x : GroupItem) :=
  if x.kind == .partnershipSOrLLC && x.certifiedNoOtherEarnedIncome then
    x.caIncome - x.qualifyingEarnedDeduction else x.caIncome

def allowedCredit (x : GroupItem) :=
  match x.kind with
  | .partnershipSOrLLC => x.entityCredit
  | .director => 0
  | .alienService => x.credit19002

def groupSurtaxCents (allCA thisCA : Nat) := if allCA > 1000000 then thisCA else 0
def individualSurtaxCents (sameBase : Nat) := sameBase-1000000

theorem first_million (ca : Nat) (over : ca > 1000000) :
    groupSurtaxCents ca ca = individualSurtaxCents ca + 1000000 := by
  unfold groupSurtaxCents individualSurtaxCents
  exact (ite_eq_left over).trans (Nat.sub_add_cancel (Nat.le_of_lt over)).symm

structure GroupLine where
  base : Nat
  regularMills : Nat
  behavioralCents : Nat
  separateCreditToReview : Nat
  noNumberMayStillJoin : Bool
  deriving DecidableEq, ToJson, Repr

def groupLine (total : Nat) (x : GroupItem) : GroupLine :=
  ⟨share x,share x*123,groupSurtaxCents total (share x),allowedCredit x,
   x.kind == .alienService && !x.alienHasTaxNumber⟩

structure GroupElection where
  nonresidentEligibleIndividualElected : Bool
  entityEligibleAndMadeGroupElection : Bool
  entireCaIncomeOnGroups : Bool
  totalGroupBase : Nat
  item : GroupItem

def eachGroup (k : GroupKind) := direct (fun x : GroupElection =>
  x.nonresidentEligibleIndividualElected && x.entityEligibleAndMadeGroupElection &&
    x.entireCaIncomeOnGroups && x.item.kind == k && share x.item ≤ x.totalGroupBase)
  (fun x => (groupLine x.totalGroupBase x.item,
    "Agent pays tax, additions, interest and penalties. FTB may adjust the income."))

def partnerGroup : Article "CA:18535" := ⟨eachGroup .partnershipSOrLLC⟩
def directorGroup : Article "CA:18536" := ⟨eachGroup .director⟩
def alienGroup : Article "CA:18537" := ⟨eachGroup .alienService⟩

structure Groups where
  confirmedSameNonresidentAllCASourceGroupElectionsAndQualifications : Bool
  items : List GroupItem
  deriving ToJson, FromJson, Repr
structure GroupTax where
  lines : List GroupLine
  totalGroupBase : Nat
  totalBehavioralCents : Nat
  individualBehavioralCentsOnSameBase : Nat
  deriving DecidableEq, ToJson, Repr

def aggregateGroups (items : List GroupItem) : GroupTax :=
  let total := (items.map share).sum
  let lines := items.map (groupLine total)
  ⟨lines,total,(lines.map GroupLine.behavioralCents).sum,individualSurtaxCents total⟩

theorem sum_over_groups (items : List GroupItem) :
    let x := aggregateGroups items
    x.totalBehavioralCents = groupSurtaxCents x.totalGroupBase x.totalGroupBase := by
  change (((items.map (groupLine (items.map share).sum)).map GroupLine.behavioralCents).sum) =
    groupSurtaxCents (items.map share).sum (items.map share).sum
  by_cases h : (items.map share).sum > 1000000 <;>
    simp [List.map_map,Function.comp_def,groupLine,groupSurtaxCents,h]
  clear h
  induction items <;> simp_all

def grouped (g : Groups) : Except String GroupTax := do
  if !g.confirmedSameNonresidentAllCASourceGroupElectionsAndQualifications || g.items.isEmpty ||
    (g.items.any (fun x => x.qualifyingEarnedDeduction > x.caIncome ||
      (x.qualifyingEarnedDeduction > 0 && (!x.certifiedNoOtherEarnedIncome || x.kind != .partnershipSOrLLC)) ||
      (x.entityCredit > 0 && x.kind != .partnershipSOrLLC) ||
      (x.credit19002 > 0 && x.kind != .alienService))) then
    throw "Check each eligibility, certified deduction, credit and agent. All nonnegative group bases of the same individual required."
  return aggregateGroups g.items

def twoGroups (second : Nat) : Groups :=
  let g : GroupItem := ⟨.director,500000,0,false,0,0,true⟩
  ⟨true,[g,{g with caIncome := second}]⟩

theorem combined_test :
    (grouped (twoGroups 500000)).toOption.map (·.totalBehavioralCents) = some 0 ∧
    (grouped (twoGroups 500001)).toOption.map (·.totalBehavioralCents) = some 1000001 := by decide +kernel

end TaxLaw.Returns
