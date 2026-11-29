import TaxLaw.SocietyExchange
namespace TaxLaw.GoodsLaw
open Lean
open California (Date)
deriving instance Repr,ToJson,FromJson for Shops.Project
deriving instance Repr,ToJson,FromJson for Shops.Pollution
deriving instance Repr,ToJson,FromJson for Shops.Pawn
-- Operative periods refer to these particular amendments, with the
-- paragraph numbers of PRC 26003 its version supplies (project, party).
def planLease (next : Bool) (z : Shops.Project) : Option (Nat × Nat × Bool) :=
  if !z.date.valid || z.date.stamp < 20251001 || next != decide (z.date.year ≥ 2028) then none
  else if next then some (7,6,Shops.projectAfter z) else some (8,7,Shops.projectBefore z)
theorem references_change (b : Bool) (x : Shops.Project) (v : Nat × Nat × Bool) :
   planLease b x = some v ↔ x.date.valid ∧ 20251001 ≤ x.date.stamp ∧ (b ↔ 2028 ≤ x.date.year) ∧
     (v.1 = if b then 7 else 8) ∧ v.2.1+1=v.1 ∧
      Identifies (x.projectAndPartyUnderOperative26003 ∧
             (x.leaseOrTransferToParticipant ∨ (¬b ∧ x.toContractorIntegralConstructionForParty))) v.2.2 := by
   obtain ⟨a,c,d⟩ := v
   cases b <;> simp [planLease,Shops.projectAfter,Shops.projectBefore,Identifies] <;> grind
def pollution (q : Date × Shops.Pollution) :=
   let x := q.2
   if q.1.valid && 2026 ≤ q.1.year then some (x.division27AndAlso1999Definition &&
       (x.participantToAuthorityTitle || x.authorityToParticipantLeaseOrTitle) &&
        !(x.refundsOutsideBonds && x.authorityFindsQualified)) else none
theorem exception_for_refinancing (q : Date × Shops.Pollution) (v : Bool) :
   pollution q = some v ↔ q.1.valid ∧ 2026 ≤ q.1.year ∧ Identifies
      (q.2.division27AndAlso1999Definition ∧ (q.2.participantToAuthorityTitle ∨
       q.2.authorityToParticipantLeaseOrTitle) ∧
       (¬q.2.refundsOutsideBonds ∨ ¬q.2.authorityFindsQualified)) v := by
   simp [pollution,Identifies];grind
def redemption (z : Shops.Pawn) :=
  if z.vested.valid && z.boughtBack.valid && 20260713 ≤ z.boughtBack.stamp && z.boughtBack.year < 2032
   then some (Shops.timelyRedemption z) else none
def AmountOnLoan (z : Shops.Pawn) :=
   z.requiredConsideration = z.outstandingIncludingAccruedAtVesting +
       if z.loanCents ≤ 249999 then z.statutoryChargesAndInterestToTransfer
       else z.lastContractRateChargesAndInterestToTransfer
theorem redeemed_by_same_pledgor (z : Shops.Pawn) (v : Bool) :
   redemption z = some v ↔ z.vested.valid ∧ z.boughtBack.valid ∧
    20260713 ≤ z.boughtBack.stamp ∧ z.boughtBack.year < 2032 ∧
    Identifies (z.originalSalesTaxDocumented ∧ z.fromPawnbrokerToOriginalPledgorAfter21201 ∧
       z.vested.stamp ≤ z.boughtBack.stamp ∧ z.boughtBack.stamp ≤ (Procedure.months z.vested 6).stamp ∧
       AmountOnLoan z) v := by
    simp [redemption,Shops.timelyRedemption,Shops.mayCharge,Identifies,AmountOnLoan]
    grind (splits := 17)
deriving instance Repr,ToJson,FromJson for Shops.SaleBack
-- Some false = excluded. Some true = included at termination.
def backs (x : Shops.SaleBack) :=
  if !x.firstFunctionalUse.valid || !x.saleAndLeaseBack.valid ||
     civilDay x.saleAndLeaseBack < civilDay x.firstFunctionalUse || x.saleAndLeaseBack.year<1991 then none
  else some (if Shops.qualifiesBack x then some x.returnsTitleAtTermination else none)
theorem back_until_termination (x : Shops.SaleBack) (v : Option Bool) :
   backs x = some v ↔ x.firstFunctionalUse.valid ∧ x.saleAndLeaseBack.valid ∧
     1991 ≤ x.saleAndLeaseBack.year ∧ civilDay x.firstFunctionalUse ≤ civilDay x.saleAndLeaseBack ∧
     (v = if x.sameOwnerAndTaxPaidOnPurchase ∧ civilDay x.saleAndLeaseBack-civilDay x.firstFunctionalUse ≤ 90
       then some x.returnsTitleAtTermination else none) := by
   simp [backs,Shops.qualifiesBack];grind
end TaxLaw.GoodsLaw
