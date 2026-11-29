import TaxLaw.CargoDocuments
namespace TaxLaw.GoodsLaw
open Lean
open SalesAct (Payee Debt)
def FullElection (p : Debt) (e : SalesAct.Election) :=
   e.recognizedDirectHolderAffiliateOrAssignee ∧ e.retainedElectionBothSigned ∧
   e.irrevocablyTransferred ∧ e.noDeductionClaimedOrAllowed ∧ e.validClaim ∧
    p.writtenOff.year < 2025 ∧ p.claimed.year < 2028 ∧
    ∃ d, p.retailerTaxReportedPaid = some d ∧ 2000 ≤ d.year ∧ d.stamp ≤ p.claimed.stamp
theorem grandfathered (p : Debt) (e : SalesAct.Election) :
    SalesAct.lenderElection p e ↔ FullElection p e := by
   cases j : p.retailerTaxReportedPaid <;> simp [SalesAct.lenderElection,FullElection,j,and_assoc]
def WhoMayClaim (x : Debt) (a : Payee) :=
  x.worthlessIncomeReturnOrNonfilerGAAP ∧ x.writtenOff.stamp ≤ x.claimed.stamp ∧
    ((x.heldBy = .retailer ∧ a = .retailer) ∨
     (x.heldBy = .affiliate ∧ x.claimed.year < 2025 ∧ a = .affiliate) ∨
     (x.heldBy = .lender ∧ ∃ e, x.election = some e ∧ FullElection x e ∧
                   a = if e.electLender then .lender else .retailer))
theorem person_with_claim (x : Debt) (a : Payee) :
   SalesAct.claimant x = some a ↔ WhoMayClaim x a := by
   cases t : x.heldBy <;> cases e : x.election <;>
      simp [SalesAct.claimant,WhoMayClaim,t,e,←grandfathered] <;> grind
def possibleClaim (later : Bool) (p : Debt) :=
   p.claimed.valid && 2025 ≤ p.claimed.year && (later == decide (2028 ≤ p.claimed.year)) &&
    p.writtenOff.valid && p.writtenOff.stamp ≤ p.claimed.stamp &&
    p.retailerTaxReportedPaid.all (fun t => t.valid && t.stamp ≤ p.claimed.stamp) &&
    p.laterCollectionOnSameBaseCents ≤ p.chargeOffBaseCents && p.originalRatePPM ≤ 1000000
structure AccountClaim where
    who : Payee
    unpaidMeasureRelieved : Nat
    paidMeasureForDeductionOrRefund : Nat
    restoreOnRecovery : Nat
    taxOnRecovery : Nat
    lender6451InsteadOfFirstRetailReturn : Bool
    deriving Repr,DecidableEq,ToJson
def recoveryOrder (x : Debt) (a : Payee) : AccountClaim :=
    let paid := x.retailerTaxReportedPaid.isSome
    let received := x.laterCollectionOnSameBaseCents
    ⟨a,if paid then 0 else x.chargeOffBaseCents,if paid then x.chargeOffBaseCents else 0,
       received,California.ppm received x.originalRatePPM,a == .lender⟩
def writeOff (later : Bool) (x : Debt) :=
   if possibleClaim later x then some ((SalesAct.claimant x).map (recoveryOrder x)) else none
def Restore (x : Debt) (c : AccountClaim) :=
    WhoMayClaim x c.who ∧ c.unpaidMeasureRelieved + c.paidMeasureForDeductionOrRefund = x.chargeOffBaseCents ∧
    (if x.retailerTaxReportedPaid.isSome then c.unpaidMeasureRelieved = 0 else c.paidMeasureForDeductionOrRefund = 0) ∧
    c.restoreOnRecovery = x.laterCollectionOnSameBaseCents ∧
    c.taxOnRecovery = California.ppm c.restoreOnRecovery x.originalRatePPM ∧
    Identifies (c.who = .lender) c.lender6451InsteadOfFirstRetailReturn
theorem recover_partial_charges (b : Bool) (x : Debt) (v : Option AccountClaim) :
  writeOff b x = some v ↔ possibleClaim b x ∧ (∀ c, v = some c ↔ Restore x c) := by
  have h (r : AccountClaim) : (SalesAct.claimant x).map (recoveryOrder x) = some r ↔ Restore x r := by
     cases t : SalesAct.claimant x <;> cases r <;>
       simp [Restore,recoveryOrder,t,←person_with_claim,Identifies] <;> grind
  simp [writeOff,←givesOption _ v _ h]
structure ChangeElection where
   lastValidElection : Option Payee
   next : Option Payee
   newFormPreparedSignedAndRetainedByBoth : Bool
   deriving Repr,ToJson,FromJson
def inEffect (q : ChangeElection) :=
    if q.lastValidElection == some .affiliate || q.next == some .affiliate then none
    else some (if q.newFormPreparedSignedAndRetainedByBoth then q.next else q.lastValidElection)
theorem two_signatures (q : ChangeElection) (v : Option Payee) :
    inEffect q = some v ↔ q.lastValidElection ≠ some .affiliate ∧ q.next ≠ some .affiliate ∧
   ((q.newFormPreparedSignedAndRetainedByBoth ∧ v=q.next) ∨ (¬q.newFormPreparedSignedAndRetainedByBoth ∧ v=q.lastValidElection)) := by
    simp [inEffect];grind
end TaxLaw.GoodsLaw
