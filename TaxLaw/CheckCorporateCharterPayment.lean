import TaxLaw.CheckCorporateCaliforniaCharge

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)
namespace Commencing

inductive Certificate where
  | exempt | waived
  deriving Repr, ToJson, FromJson, DecidableEq

structure Filing where
  entered : Date
  domesticArticlesOrForeignQualification : Bool
  creditUnion : Bool
  relief : Option Certificate
  deriving Repr, ToJson, FromJson

inductive Transfer where
  | ftbCertifiesToSecretaryIndividuallyOrByClass (basis : Certificate)
  | payWithArticlesOrForeignDesignationAndSecretaryTransmitsToFTB (dollars : Nat)
  deriving Repr, ToJson, DecidableEq

def filingGap := "需核实在加州注册或取得州内经营资格的日期"

def deposit (x : Filing) : Outcome Transfer :=
  requireFacts x.entered.valid filingGap <|
    if x.entered.year < 2001 || !x.domesticArticlesOrForeignQualification then .outside
    else match x.relief with
      | some basis => .special (.ftbCertifiesToSecretaryIndividuallyOrByClass basis)
      | none => if x.creditUnion then .ordinary (.payWithArticlesOrForeignDesignationAndSecretaryTransmitsToFTB 25)
          else .outside

def TransferRule (x : Filing) (v : Outcome Transfer) :=
  let registered := x.domesticArticlesOrForeignQualification ∧ 2001 ≤ x.entered.year
  Supported x.entered.valid filingGap
     ((v = .outside ∧ (¬registered ∨ (¬x.creditUnion ∧ x.relief = none))) ∨
      (registered ∧ ∃ c, x.relief = some c ∧ v = .special (.ftbCertifiesToSecretaryIndividuallyOrByClass c)) ∨
      (registered ∧ x.relief = none ∧ x.creditUnion ∧
          v = .ordinary (.payWithArticlesOrForeignDesignationAndSecretaryTransmitsToFTB 25))) v

theorem union_at_filing (x : Filing) (v : Outcome Transfer) :
    deposit x = v ↔ TransferRule x v := by
  apply supported Iff.rfl
  cases x.relief <;> simp <;> grind

def charter := rule TransferRule deposit union_at_filing ⟨⟨2025,3,1⟩,true,true,none⟩

theorem waived_at_formation :
    deposit ⟨⟨2025,3,1⟩,true,true,some .waived⟩ =
      .special (.ftbCertifiesToSecretaryIndividuallyOrByClass .waived) := by decide +kernel

end Commencing
end TaxLaw.CheckCorporate
