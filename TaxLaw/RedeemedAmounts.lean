import TaxLaw.CarryByPurpose
namespace TaxLaw.BondLaw
open Lean
open Alt (Purpose)
structure Maturing where
 program : Purpose
 amount : Nat
 refundedOutstanding : Nat
 advance : Bool
 firstIssued : California.Date
 matures : California.Date
 averageMaturityOfRefunded : California.Date
 deriving Repr,FromJson,ToJson
def finalMaturity (x : Maturing) : Option Nat :=
 let years?:=match x.program with
 | .studentLoan=>some 17 | .mortgage=>some 32 | _=>none
 years?.map (fun y=>max (ISO.afterMonths x.firstIssued (y*12)).stamp x.averageMaturityOfRefunded.stamp)
def remainingFace (x : Maturing) :=
 if x.advance || (finalMaturity x).any (·<x.matures.stamp) then x.amount else x.amount-x.refundedOutstanding
theorem no_acceleration (x : Maturing) (v : Nat) :
 some (remainingFace x)=some v ↔
 let s:=x.matures.stamp
 if x.advance ∨ (s>x.averageMaturityOfRefunded.stamp ∧
 ((x.program=.studentLoan ∧ s>(ISO.afterMonths x.firstIssued 204).stamp) ∨
  (x.program=.mortgage ∧ s>(ISO.afterMonths x.firstIssued 384).stamp)))
 then v=x.amount else v+min x.refundedOutstanding x.amount=x.amount := by
 unfold remainingFace finalMaturity
 cases x.program <;>simp <;>grind
structure NewRentalLoan where
 net : Nat
 oldRentalUse : Nat
 repaid : California.Date
 usedAgain142d : California.Date
 original : California.Date
 refunded : California.Date
 refinanced : California.Date
 finalMaturity : California.Date
 alreadyRefinancedUnderRule : Bool
 approved147BeforeIssuance : Bool
 newPrincipal : Nat
 oldPrincipal : Nat
 deriving Repr,FromJson,ToJson
def recycles (x : NewRentalLoan) :=
 Issue.percentAtLeast 95 x.oldRentalUse x.net &&
 x.repaid.stamp≤x.usedAgain142d.stamp && x.usedAgain142d.stamp<(ISO.afterMonths x.repaid 6).stamp &&
 x.refinanced.stamp≤(ISO.afterMonths x.original 48).stamp &&
 x.finalMaturity.stamp≤(ISO.afterMonths x.refunded 408).stamp &&
 !x.alreadyRefinancedUnderRule && x.approved147BeforeIssuance
def treatedAsRefund (x : NewRentalLoan) :=
 if recycles x then min x.newPrincipal x.oldPrincipal else 0
theorem recycle_only_once (x : NewRentalLoan) (v : Nat) :
 some (treatedAsRefund x)=some v ↔
 if ¬Issue.percentAtLeast 95 x.oldRentalUse x.net ∨ ¬x.approved147BeforeIssuance ∨ x.alreadyRefinancedUnderRule ∨
 x.usedAgain142d.stamp<x.repaid.stamp ∨ x.usedAgain142d.stamp≥(ISO.afterMonths x.repaid 6).stamp ∨
 x.refinanced.stamp>(ISO.afterMonths x.original 48).stamp ∨ x.finalMaturity.stamp>(ISO.afterMonths x.refunded 408).stamp
 then v=0 else v=min x.oldPrincipal x.newPrincipal := by
 simp [treatedAsRefund,recycles,Nat.min_comm];grind
def studentDate (day : Nat) : Maturing :=
 ⟨.studentLoan,1000000,800000,false,⟨2010,1,31⟩,⟨2027,2,day⟩,⟨2027,2,27⟩⟩
def newRental : NewRentalLoan :=
 ⟨100,95,⟨2025,1,1⟩,⟨2025,6,30⟩,⟨2021,6,30⟩,⟨2021,6,30⟩,⟨2025,6,30⟩,
 ⟨2055,6,30⟩,false,true,85,75⟩
end TaxLaw.BondLaw
