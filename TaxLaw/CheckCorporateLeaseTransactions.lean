import TaxLaw.CheckCorporateSalesDates
import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.PublicPurpose

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

/-- The vehicle and the historical safe-harbor classification
    are determined under the provisions of the 1954 Code specified
    by §6010.11. -/
def transitVehicles := established "IRC 1954 qualified vehicle and type of historical lease"
  GoodsLaw.code1954_vehicle103b9 (true,.saleLeasebackWithSafeHarbor)

inductive TitleEvent where
  | transferToLessor | leaseBack | titleToLesseeAtTermination
  deriving Repr, ToJson, FromJson, DecidableEq

structure LeaseEvent where
  tangibleSoldAndLeasedToSamePerson : Bool
  executed : Date
  consummated : Date
  firstFunctionalUseBySellerBeforeOrAtConsummation : Option Date
  sellerPaidCaliforniaSalesTaxReimbursementOnPurchase : Bool
  sellerPaidCaliforniaUseTaxOnPurchase : Bool
  event : TitleEvent
  deriving Repr, ToJson, FromJson

inductive TransactionClass where
  | noChangeBy6010point65 | includedSaleAndPurchase | excludedSaleAndPurchase
  deriving Repr, ToJson, DecidableEq

def validHistory (q : LeaseEvent) :=
  q.executed.valid && q.consummated.valid && q.executed.stamp ≤ q.consummated.stamp &&
    q.firstFunctionalUseBySellerBeforeOrAtConsummation.all (fun d => d.valid && d.stamp ≤ q.consummated.stamp)

def acquisitionLease (q : LeaseEvent) :=
  q.tangibleSoldAndLeasedToSamePerson && q.executed.stamp ≥ 19910101 &&
   (q.sellerPaidCaliforniaUseTaxOnPurchase || q.sellerPaidCaliforniaSalesTaxReimbursementOnPurchase) &&
   q.firstFunctionalUseBySellerBeforeOrAtConsummation.all (fun d => civilDay q.consummated ≤ civilDay d + 90)

def TimelyAcquisition (q : LeaseEvent) :=
  19910101 ≤ q.executed.stamp ∧ q.tangibleSoldAndLeasedToSamePerson ∧
    (q.sellerPaidCaliforniaSalesTaxReimbursementOnPurchase ∨ q.sellerPaidCaliforniaUseTaxOnPurchase) ∧
    ¬∃ d, q.firstFunctionalUseBySellerBeforeOrAtConsummation = some d ∧
       civilDay q.consummated - civilDay d > 90

def leasebackClassification (q : LeaseEvent) : Option TransactionClass :=
  if !validHistory q then none else
  if !acquisitionLease q then some .noChangeBy6010point65 else
  if q.event == .titleToLesseeAtTermination then some .includedSaleAndPurchase
  else some .excludedSaleAndPurchase

def TitleAndLease (q : LeaseEvent) (c : TransactionClass) :=
  validHistory q ∧ match c with
    | .noChangeBy6010point65 => ¬TimelyAcquisition q
    | .excludedSaleAndPurchase => TimelyAcquisition q ∧ q.event ∈ [TitleEvent.transferToLessor,.leaseBack]
    | .includedSaleAndPurchase => TimelyAcquisition q ∧ q.event = .titleToLesseeAtTermination

theorem title_back_after_ninety_day_acquisition (q : LeaseEvent) (c : TransactionClass) :
    leasebackClassification q = some c ↔ TitleAndLease q c := by
  have timely : acquisitionLease q ↔ TimelyAcquisition q := by
    cases h : q.firstFunctionalUseBySellerBeforeOrAtConsummation <;>
      simp [acquisitionLease,TimelyAcquisition,h] <;> grind
  cases c <;> cases h : q.event <;>
    simp [TitleAndLease,leasebackClassification,h,←timely] <;> grind

def springLease : LeaseEvent :=
  ⟨true,⟨2025,3,22⟩,⟨2025,4,1⟩,some ⟨2025,1,1⟩,true,false,.leaseBack⟩

def acquisitionSaleAndLeaseback := established "Binding agreement, consummation and prior functional use dates"
  title_back_after_ninety_day_acquisition springLease

theorem return_of_title_after_excluded_lease :
    leasebackClassification springLease = some .excludedSaleAndPurchase ∧
    leasebackClassification {springLease with event := .titleToLesseeAtTermination} =
      some .includedSaleAndPurchase ∧
    leasebackClassification {springLease with consummated := ⟨2025,4,2⟩} =
      some .noChangeBy6010point65 := by decide +kernel

end TaxLaw.CheckCorporate
