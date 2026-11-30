import TaxLaw.ReadingEveryParagraph
import TaxLaw.PurchasingAQualifiedVehicle
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

structure DealerElection where
  sellerRegisteredAndCompliant : Bool
  disclosedPrice : Bool
  disclosedCreditAndIncentives : Bool
  disclosedPayment : Bool
  disclosuresBeforeElectionBySale : Bool
  amountPaidToBuyerBySale : Nat
  otherIncentivesDoNotBlockElection : Bool
  electionDoesNotCutOtherIncentives : Bool
  electionByPurchaseWithRequiredAttestations : Bool
  priorTransfersThisYear : Nat
  earlierUsedTransferThisYear : Bool
  sentVINToSecretary : Bool
  treasuryAdvance : Nat
  reasonableCauseForExcess : Bool
  deriving ToJson,FromJson,Repr

inductive EventFollowingSale where
  | retained | cancelledBeforePlacement | returned (onDay : Date) | resold (onDay : Date)
  deriving ToJson,FromJson,Repr,DecidableEq

inductive AfterSale where
  | none | noSale | returnedWithin30 | resoldWithin30
  deriving Repr,ToJson,DecidableEq

def disposition8936 (sale : Date) (event : EventFollowingSale) : Option AfterSale :=
  let onDay := fun (d : Date) (a : AfterSale) =>
     if !d.valid || d.stamp<sale.stamp then none
     else if civilDay d ≤ civilDay sale+30 then some a else some .none
  match event with
  | .retained => some .none
  | .cancelledBeforePlacement => some .noSale
  | .returned d => onDay d .returnedWithin30
  | .resold d => onDay d .resoldWithin30

structure VehicleBuyer where
  current : AutoAnnual
  previous : AutoAnnual
  individual : Bool
  forUseOrForNewCarLease : Bool
  buyingToResell : Bool
  singleClaimForVIN : Bool
  electedOut : Bool
  returnIncludesVIN : Bool
  abroad50b1 : Bool
  selected179Expense : Bool
  businessBasisPoints : Nat
  nonrefundableRoom : Nat
  disposition : EventFollowingSale
  transfer : Option DealerElection
  deriving Repr,ToJson,FromJson

def fullDisclosure (e : DealerElection) :=
  e.disclosuresBeforeElectionBySale && e.disclosedPrice && e.disclosedCreditAndIncentives && e.disclosedPayment
def noInterference (e : DealerElection) :=
  e.otherIncentivesDoNotBlockElection && e.electionDoesNotCutOtherIncentives
def eligibleDealer (e : DealerElection) (seller : SellerInformation) (amount : Nat) :=
  licensed seller.license && e.sellerRegisteredAndCompliant && fullDisclosure e &&
    e.amountPaidToBuyerBySale == amount && noInterference e

def validElection (factory : Bool) (amount : Nat) (b : VehicleBuyer) (s : SellerInformation) :=
  b.transfer.any (fun e => b.individual && (!factory || b.businessBasisPoints<5000) &&
     e.priorTransfersThisYear<2 && (factory || !e.earlierUsedTransferThisYear) &&
     e.electionByPurchaseWithRequiredAttestations && eligibleDealer e s amount)

def taxOrBusiness38 (factory : Bool) (credit bps : Nat) : Nat :=
  if !factory then 0 else if bps≥5000 then credit else
     min credit ((credit*bps+5000)/10000)

structure CarPayment where
  determinedVehicleCredit : Nat
  nonrefundableApplied : Nat
  toSection38 : Nat
  transferredToSeller : Nat
  purchaserRecapture : Nat
  dealerExcessPlusAdditionCents : Nat
  netBasisReduction : Nat
  sellerElectionCancelled : Bool
  deriving Repr,DecidableEq,ToJson

def zeroCar : CarPayment := ⟨0,0,0,0,0,0,0,false⟩

def excessAdvanceCents (e : DealerElection) (permitted : Nat) :=
   (e.treasuryAdvance-permitted) * if e.reasonableCauseForExcess then 100 else 120

-- For valid transfers, income ineligibility or prompt resale causes
-- purchaser recapture. Return to dealer within 30 days instead unwinds
-- the transfer; regulations presume reasonable cause for that return.
def assignCar (b : VehicleBuyer) (factory : Bool) (amount : Nat) (below : Bool)
    (event : AfterSale) : CarPayment :=
  match b.transfer with
  | none =>
    if !below || b.electedOut || event  !=  .none then zeroCar
    else
      let business := taxOrBusiness38 factory amount b.businessBasisPoints
      ⟨amount,min b.nonrefundableRoom (amount-business),business,0,0,0,amount,false⟩
  | some e =>
    if event == .returnedWithin30 || event == .noSale then
       let returnRelief := event == .returnedWithin30
       {zeroCar with
        dealerExcessPlusAdditionCents:=excessAdvanceCents {e with reasonableCauseForExcess:=returnRelief || e.reasonableCauseForExcess} 0,
        sellerElectionCancelled:=true}
    else
       let recapture := if !below || event == .resoldWithin30 then amount else 0
       ⟨amount,0,0,amount,recapture,excessAdvanceCents e amount,amount-recapture,false⟩

theorem no_duplicate_transfer (b : VehicleBuyer) (newCar below : Bool) (grant : Nat) (next : AfterSale) :
    let x := assignCar b newCar grant below next
    x.transferredToSeller = 0 ∨ (x.nonrefundableApplied=0 ∧ x.toSection38=0) := by
  cases h : b.transfer <;> simp only [assignCar,h] <;> split <;> simp [zeroCar]

theorem matching_advance (e : DealerElection) (amount : Nat) (h : e.treasuryAdvance≤amount) :
    excessAdvanceCents e amount=0 := by simp [excessAdvanceCents,Nat.sub_eq_zero_of_le h]

def transferToSeller (n : Nat) : DealerElection :=
  ⟨true,true,true,true,true,n,true,true,true,0,false,true,n,false⟩

def wageBuyer (present past : Int) : VehicleBuyer :=
  ⟨⟨.single,⟨present,0,0,0⟩⟩,⟨.single,⟨past,0,0,0⟩⟩,true,true,false,true,false,true,false,false,
    0,1325,.retained,none⟩
end TaxLaw.HouseholdCreditsLaw
