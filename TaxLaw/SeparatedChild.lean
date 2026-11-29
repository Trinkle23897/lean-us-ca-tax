import TaxLaw.CustodyRecords
namespace TaxLaw.OrdinaryBase
open Lean
open PersonalCredit
inductive CustodyBasis where
  | noRelease | current (d : ReleaseDocument) | prior (w : OldOrder)
  deriving Repr,ToJson,FromJson
def transfers152 (p : TwoParents) (w : CustodyBasis) :=
  common152e p && (match w with
    | .noRelease => false
    | .current d => attached152 d
    | .prior v => oldRelease v p.other)
-- Other criteria, including joint return, citizenship, age and
-- own support for QC and gross income for QR, are not waived.
def noncustodial (p : TwoParents) (w : CustodyBasis) (remainingQC remainingQR : Bool) :=
  transfers152 p w && (remainingQC || remainingQR)

def bothMedical213 (p : TwoParents) := common152e p
def both105b132hSufficient (p : TwoParents) (w : CustodyBasis) := transfers152 p w
theorem medical_without_release (p : TwoParents) (w : CustodyBasis) :
    (common152e p → bothMedical213 p ∧ !transfers152 p .noRelease) ∧
    (transfers152 p w → bothMedical213 p ∧ both105b132hSufficient p w) ∧
    (p.multipleSupportInstead → !bothMedical213 p ∧ !transfers152 p w) ∧
    !noncustodial p w false false := by
  simp [bothMedical213,both105b132hSufficient,noncustodial,transfers152,common152e]; grind
theorem common_requirements (p : TwoParents) :
    common152e p ↔ p.separated ≠ .none ∧
      2*(forChild p.custodian+forChild p.other) >
          forChild p.custodian+forChild p.other+p.nonparentSupport ∧
      183 ≤ p.daysEitherHadLegalCustody ∧ p.daysEitherHadLegalCustody ≤ 365 ∧
      p.multipleSupportInstead = false := by
  simp [common152e]; grind

inductive Purpose152 where | dependency | childCredit | filingStatus | earnedCredit | care | other
  deriving DecidableEq, Repr,ToJson,FromJson
def coveredAbode (p : Purpose152) :=
  [Purpose152.dependency,.childCredit,.filingStatus,.earnedCredit].contains p
def protection (m : MissingChild) (l : Link) (p : Purpose152) : Bool × Bool :=
  let common := directChild l && protectedChild m
  (common && coveredAbode p && m.togetherBefore ≤ m.priorDays && 2*m.togetherBefore > m.priorDays,
   common && m.wasRelativeBefore)
theorem care_not_deemed (m : MissingChild) (l : Link) (p : Purpose152) :
    !(protection m l .care).1 ∧
    (protection m l .care).2 = (protection m l p).2 ∧
    (2*m.togetherBefore ≤ m.priorDays → !(protection m l p).1) := by
  simp [protection,coveredAbode]; grind
theorem close_of_protection (m : MissingChild) (l : Link) (p : Purpose152) :
    (m.yearTurns18 < m.yearBegin ∨ m.deathDeterminationYear.any (· < m.yearBegin) →
      protection m l p = (false,false)) ∧
    (m.yearTurns18 = m.yearBegin → m.deathDeterminationYear = none →
     m.nonFamilyKidnappingPresumedByAuthorities → m.yearEndsWhileMissing → protectedChild m) := by
  simp [protection,protectedChild]; grind
end TaxLaw.OrdinaryBase
