import TaxLaw.WorkshopIncome
namespace TaxLaw.OrdinaryBase
open Lean
open Lists
inductive Separation152 where
  | decree | writtenAgreement | apartLastSixMonths | none
  deriving DecidableEq, Repr,ToJson,FromJson
structure CostParent where
  paid : Nat
  remarried : Bool
  spousePaid : Nat
  deriving Repr,ToJson,FromJson
def forChild (p : CostParent) := attributedSupport p.remarried true p.paid p.spousePaid

structure TwoParents where
  separated : Separation152
  custodian : CostParent
  other : CostParent
  nonparentSupport : Nat
  daysEitherHadLegalCustody : Nat
  multipleSupportInstead : Bool
  deriving Repr,ToJson,FromJson
def common152e (p : TwoParents) :=
  p.separated != .none && forChild p.custodian + forChild p.other > p.nonparentSupport &&
  p.daysEitherHadLegalCustody ≥ 183 && p.daysEitherHadLegalCustody ≤ 365 &&
  !p.multipleSupportInstead

inductive Writing where
  | form8332OrSinglePurposeEquivalent
  | decreePages (effectiveYear : Nat) (coverAllTermsDatedSignature : Bool)
  deriving Repr,ToJson,FromJson
def properDocument : Writing → Bool
  | .form8332OrSinglePurposeEquivalent => true
  | .decreePages year pages => 1985 ≤ year && year ≤ 2008 && pages
structure ReleaseDocument where
  writing : Writing
  signedUnconditionalNonclaimDesignatesOtherAndYear : Bool
  attachedThisYear : Bool
  revocationCovers2025AndReasonableWrittenNoticeYear : Option Nat
  deriving Repr,ToJson,FromJson
def signed8332 (d : ReleaseDocument) :=
  properDocument d.writing && d.signedUnconditionalNonclaimDesignatesOtherAndYear &&
    !d.revocationCovers2025AndReasonableWrittenNoticeYear.any (· < 2025)
def attached152 (d : ReleaseDocument) := signed8332 d && d.attachedThisYear
theorem prescribed_declaration (d : ReleaseDocument) :
    Lists.read (.logic .allOf) [71,72] (evidenceFor [(71,signed8332 d),(72,d.attachedThisYear)]) =
      .resolved (.test (.condition (attached152 d))) := by evaluate_group; rfl
theorem recent_decree (d : ReleaseDocument) (y : Nat) (copy : Bool) (new : 2009 ≤ y) :
    attached152 {d with writing := .decreePages y copy} = false := by
  simp [attached152,signed8332,properDocument,show ¬y ≤ 2008 by omega]

structure OldOrder where
  decreeOrWrittenAgreement : Bool
  executionYear : Nat
  givesOther151OnJanuary11985AndThisYear : Bool
  modifiedToDisapplyAfter1984 : Bool
  deriving Repr,ToJson,FromJson
def oldInstrument (w : OldOrder) :=
  w.decreeOrWrittenAgreement && w.executionYear < 1985 &&
    w.givesOther151OnJanuary11985AndThisYear && !w.modifiedToDisapplyAfter1984
def oldRelease (w : OldOrder) (other : CostParent) :=
  oldInstrument w && forChild other ≥ 600
theorem earlier_order (w : OldOrder) (other : CostParent) :
    Lists.read (.logic .allOf) [74,75]
        (evidenceFor [(74,oldInstrument w),(75,forChild other ≥ 600)]) =
      .resolved (.test (.condition (oldRelease w other))) := by evaluate_group; rfl

-- The two costs in p are already assigned after the nights
-- determination. The night-worker exception needs a separate
-- finding of qualifying days due to the night work schedule.
def custodianA (n1 n2 : Nat) (agi1 agi2 : Int) (nightWorkerGetsDays : Option Bool) :=
  nightWorkerGetsDays.orElse (fun _ => Kin.priority true agi1 (.parentAgainstParent n1 n2 agi2))
theorem custody_priority (i j : Nat) (a b : Int) (p : Bool) :
    custodianA i j a b (some p) = some p ∧
    custodianA i i a b none = Kin.prefer a b ∧
    custodianA i i a a none = none := by
  simp [custodianA,Kin.priority,Kin.prefer]
end TaxLaw.OrdinaryBase
