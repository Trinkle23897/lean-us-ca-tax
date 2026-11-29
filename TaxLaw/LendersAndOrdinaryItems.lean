import TaxLaw.OrganizedAndDoingBusiness
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (Institution)
deriving instance Repr,ToJson,FromJson,DecidableEq for Institution
inductive BankRoute where
 | national | bankOperatedByCourtAppointee | bankAssignedForCreditors | other
 deriving Repr,DecidableEq,ToJson,FromJson
def bankStatus (x : BankRoute) := provenIf (x != .other)
theorem also_banks (x : BankRoute) (v : Bool) :
 bankStatus x=some v ↔ x∈[.national,.bankOperatedByCourtAppointee,.bankAssignedForCreditors] ∧ v=true := by
 cases x <;> simp [bankStatus,positive_only]

structure Accounts where
  bank : Institution
  segregatedAssetsAndLiabilities : Bool
  onlyCoveredRegDDepositsOrExtensions : Bool
  deriving Repr,ToJson,FromJson
def facility (x : Accounts) :=
 Conform.coveredInstitution x.bank && x.segregatedAssetsAndLiabilities &&
    x.onlyCoveredRegDDepositsOrExtensions
theorem banking_abroad (x : Accounts) (v : Bool) :
 some (facility x)=some v ↔ (v=true ↔ x.segregatedAssetsAndLiabilities ∧
  x.onlyCoveredRegDDepositsOrExtensions ∧
  x.bank∈[.commercial true true,.foreignUSBranchAgency,.edge,.agreement]) := by
  cases h:x.bank <;> simp [facility,Conform.coveredInstitution,h] <;>grind

/-- Character resulting from the provision only. An affirmative
    alternative under another applicable provision also suffices. -/
theorem tax_character (gain : Bool) (q : Definitions.Trade) (v : Bool) :
   some (Definitions.recognizedOrdinary gain q)=some v ↔
   (v=true ↔ q.saleOrExchange ∧ (if gain then q.realized>0 else q.realized<0) ∧
      (q.otherLawMakesOrdinary ∨ (¬q.capitalAsset ∧ (gain → ¬q.under1231b)))) :=
   ParentLaw.ordinary_character ..
end TaxLaw.ConstructionLaw
