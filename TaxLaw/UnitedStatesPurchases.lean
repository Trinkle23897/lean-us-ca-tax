import TaxLaw.TaxableRemainder
import TaxLaw.CrossStateExempt
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Shops
deriving instance Repr,ToJson,FromJson for Authority

/-! A sale to the United States and a purchase from a federal agency
are different events. For a contractor the §6384 determination
precedes the §6381 purchaser classification. -/
inductive Capacity where
 | ownAccount | agencyForUS | ownForSubsequentResaleToUS
 deriving DecidableEq, Repr,ToJson,FromJson

structure PublicSale where
 receiptsCents : Nat
 purchaser : Authority
 capacity : Capacity
 contractorFederalContractImprovingCaliforniaRealty : Bool
 deriving Repr,ToJson,FromJson

def realtyRule (x : PublicSale) :=
 x.purchaser == .contractorRealtyInCalifornia ||
 (x.contractorFederalContractImprovingCaliforniaRealty && x.capacity != .ownAccount)

inductive GovernmentDecision where
 | otherRules | excludeReceipts (amount : Nat) | contractorReceiptsIncluded (amount : Nat)
 deriving DecidableEq,Repr,ToJson

def publicTransaction (x : PublicSale) : GovernmentDecision :=
 if realtyRule x then .contractorReceiptsIncluded x.receiptsCents
 else if government x.purchaser then .excludeReceipts x.receiptsCents else .otherRules

def namedPublicBuyer (x : Authority) :=
 x = .usOrUnincorporated ∨ x = .americanRedCross ∨ x = .incorporated true

theorem public_entities (x : Authority) : government x ↔ namedPublicBuyer x := by
 cases x with
 | incorporated y => cases y <;> simp [government,namedPublicBuyer]
 | _ => simp [government,namedPublicBuyer]

theorem us_tax_priority (x : PublicSale) (v : GovernmentDecision) :
 some (publicTransaction x)=some v ↔
 ((realtyRule x ∧ v = .contractorReceiptsIncluded x.receiptsCents) ∨
  (¬realtyRule x ∧ ((namedPublicBuyer x.purchaser ∧ v = .excludeReceipts x.receiptsCents) ∨
                   (¬namedPublicBuyer x.purchaser ∧ v = .otherRules)))) := by
 simp [publicTransaction,←public_entities];grind

def publicContract (construction : Bool) : PublicSale :=
 ⟨780000,.usOrUnincorporated,.agencyForUS,construction⟩

theorem federal_contractor :
 publicTransaction (publicContract false)=.excludeReceipts 780000 ∧
 publicTransaction (publicContract true)=.contractorReceiptsIncluded 780000 := by decide +kernel
end TaxLaw.SaleExemptionsLaw
