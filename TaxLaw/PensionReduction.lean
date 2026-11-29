import TaxLaw.DisabilityIncome
namespace TaxLaw.Subclauses
open Lean
-- Mixed awards are entered as disjoint untaxed portions (separate
-- costs and lump-sum death benefits). §86(d)(3) amounts enter once.
inductive Award where
  | titleII | railroad1974 | veterans | offset86d3 | another
  deriving ToJson,FromJson,Repr,DecidableEq
structure Untaxed where
  pensionAnnuityOrDisability : Bool
  award : Award
  excludedByNonTitle26 : Bool
  military104a4 : Bool
  foreignService808 : Bool
  dollars : Nat
  deriving ToJson,FromJson,Repr
def Untaxed.offsets (z : Untaxed) : Bool :=
  z.award == .offset86d3 ||
  (z.pensionAnnuityOrDisability &&
    (z.award == .titleII || z.award == .railroad1974 ||
    (z.award == .veterans && !z.military104a4) || z.excludedByNonTitle26))
def Untaxed.cut (form : Bool) (z : Untaxed) :=
  if z.offsets && !(form && (z.military104a4 || z.foreignService808)) then z.dollars else 0

theorem one_benefit (form : Bool) (x : Untaxed) :
    x.cut form = 0 ∨ x.cut form = x.dollars := by
  unfold Untaxed.cut;split <;> simp
theorem veterans_exception (z : Untaxed) (covered : z.pensionAnnuityOrDisability)
    (which : z.award = .veterans) (service : z.military104a4) :
    (z.offsets ↔ z.excludedByNonTitle26) ∧ z.cut true = 0 := by
  simp [Untaxed.offsets,Untaxed.cut,covered,which,service]
theorem replaces_social_security (value : Nat) (other : Bool) :
    Untaxed.cut false ⟨false,.offset86d3,other,false,false,value⟩ = value := rfl

structure AdultR where
  ageAtClose : Nat
  finding : Option FindingR
  atMandatoryAgeJanuary1 : Bool
  paid : List Portion
  excluded : List Untaxed
  deriving ToJson,FromJson,Repr
def AdultR.income (p : AdultR) := (p.paid.map Portion.income).sum
def AdultR.offset (p : AdultR) (form : Bool) := (p.excluded.map (Untaxed.cut form)).sum

-- The under-65 filing test on Schedule R adds receipt and January 1
-- tests. Report competing readings where the joint maximum can differ.
def AdultR.claimant (x : AdultR) (form : Bool) : PersonalCredit.ClaimantR :=
  ⟨x.ageAtClose ≥ 65, x.finding.any FilingDisability &&
    (!form || (x.income > 0 && !x.atMandatoryAgeJanuary1)), x.income⟩
theorem after65 (p : AdultR) (v : Bool) (senior : p.ageAtClose ≥ 65) :
    PersonalCredit.limitR (p.claimant v) = 5000 := by simp [PersonalCredit.limitR,AdultR.claimant,senior]
theorem filed_younger (p : AdultR) (age : p.ageAtClose < 65) :
    PersonalCredit.qualifiesR (p.claimant true) ↔
    p.finding.any FilingDisability ∧ p.income > 0 ∧ ¬p.atMandatoryAgeJanuary1 := by
  simp [PersonalCredit.qualifiesR,AdultR.claimant,show ¬p.ageAtClose ≥ 65 by omega]
end TaxLaw.Subclauses
