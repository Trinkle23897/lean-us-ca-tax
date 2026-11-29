import TaxLaw.TribalState
import TaxLaw.BondReturn
namespace TaxLaw.Tribal
open Lean
/-! §7871(c)(3)(B) with §§142(b)(2), 144(a)(6)(B),
  (12)(C) and 150(a)(3),(5). Net-proceeds allocations must be
  disjoint entries. The two 95% tests have different numerators. -/

structure UserGroup where
  governmentalUnit : Bool
  supportedIssueOrPaidIssuanceCost : Bool
  providedPropertyOrSpecified1253Right : Bool
  deriving Repr,FromJson,ToJson

def prohibited (u : UserGroup) :=
  !u.governmentalUnit && u.supportedIssueOrPaidIssuanceCost && u.providedPropertyOrSpecified1253Right

theorem principal_user (x : UserGroup) :
    prohibited x ↔ ¬x.governmentalUnit ∧
      x.supportedIssueOrPaidIssuanceCost ∧ x.providedPropertyOrSpecified1253Right := by
  simp [prohibited]; grind

inductive Use where
  | tangibleManufacturing
  | directAncillary (onSameSite : Bool)
  | other
  deriving Repr,DecidableEq,FromJson,ToJson

structure Expenditure where
  key : Nat
  proceeds : Nat
  use : Use
  acquisitionConstructionReconstructionImprovementOfDepreciable : Bool
  office : Bool
  onPremises : Bool
  unrelatedOfficeFunctionsAtMostDeMinimis : Bool
  heldInUSTrustForQualifyingTribeThroughoutFiveYearsEndingAtIssue : Bool
  landOfIssuer : Bool
  ownedByOrOnBehalfOfIssuer : Bool
  operatedByIssuer : Bool
  deriving Repr,FromJson,ToJson

def factoryUse (ancillary total : Nat) (a : Expenditure) :=
  a.acquisitionConstructionReconstructionImprovementOfDepreciable &&
  (!a.office || (a.onPremises && a.unrelatedOfficeFunctionsAtMostDeMinimis)) &&
  (a.use == .tangibleManufacturing || (a.use == .directAncillary true && 4*ancillary ≤ total))

def onLand (a : Expenditure) :=
  a.heldInUSTrustForQualifyingTribeThroughoutFiveYearsEndingAtIssue &&
    a.landOfIssuer && a.ownedByOrOnBehalfOfIssuer && a.operatedByIssuer

theorem auxiliary_ceiling (x : Expenditure) (n used : Nat)
    (u : x.use = .directAncillary true) (over : n < 4*used) :
    factoryUse used n x = false := by simp [factoryUse,u]; omega

theorem land_and_control (a : Expenditure) :
    onLand a ↔ a.landOfIssuer ∧ a.heldInUSTrustForQualifyingTribeThroughoutFiveYearsEndingAtIssue ∧
      a.ownedByOrOnBehalfOfIssuer ∧ a.operatedByIssuer := by simp [onLand]; grind

def onUse (f : Expenditure → Bool) (xs : List Expenditure) :=
  ((xs.filter f).map Expenditure.proceeds).sum

structure Factory where
  reserveOrReplacement : Nat
  expenses : List Expenditure
  relatedGroups : List UserGroup
  expectsAtIssueToMeetEmploymentTest : Bool
  remaining144Satisfied : Bool
  otherClassAndUseTestsVerified : Bool
  deriving Repr,FromJson,ToJson

def net (gross : Nat) (x : Factory) := gross-x.reserveOrReplacement
def spent (q : Factory) := (q.expenses.map Expenditure.proceeds).sum
def side (q : Factory) := onUse (fun a => a.use == .directAncillary true) q.expenses
def used (n : Nat) (q : Factory) := onUse (factoryUse (side q) n) q.expenses
def landed (q : Factory) := onUse onLand q.expenses

def proper (gross : Nat) (q : Factory) :=
  q.otherClassAndUseTestsVerified && q.reserveOrReplacement < gross &&
    spent q == net gross q && decide (q.expenses.map Expenditure.key).Nodup

theorem uses_bounded (q : Factory) (g : Nat) (ok : proper g q) :
    0 < net g q ∧ used (net g q) q ≤ net g q ∧ landed q ≤ net g q := by
  have bounded (xs : List Expenditure) (f : Expenditure → Bool) :
      onUse f xs ≤ (xs.map Expenditure.proceeds).sum := by
    unfold onUse
    induction xs with
    | nil => simp
    | cons a as ih => cases h : f a <;> simp [h] <;> omega
  unfold used landed
  have l := bounded q.expenses onLand
  have u := bounded q.expenses (factoryUse (side q) (net g q))
  simp only [proper,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,spent,net] at ok
  unfold net at *
  omega
end TaxLaw.Tribal
