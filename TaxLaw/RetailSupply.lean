import TaxLaw.PlatformAct
namespace TaxLaw.Shops
open SourceReading Lean
inductive Person where
  | individual | firm | partnership | venture | llc | association | club | corporation
  | estate | trust | receiver | creditorsAssignee | trustee | syndicate | publicEntity
  | otherGroup (actsAsUnit : Bool)
def statutoryPerson : Person → Bool
  | .otherGroup asUnit => asUnit
  | _ => true
def persons : Article "CA:6005" := ⟨direct (fun _ : Person => true) statutoryPerson⟩
structure Activity where
  byOrCausedByPerson : Bool
  directGain : Bool
  indirectBenefitOrAdvantage : Bool
  sellsKindTaxableIfRetailed : Bool
def business (q : Activity) :=
  q.byOrCausedByPerson && (q.directGain || q.indirectBenefitOrAdvantage)
def trade : Article "CA:6013" := ⟨direct (fun _ : Activity => true) business⟩
def seller : Article "CA:6014" :=
  ⟨direct (fun _ : Activity => true) (fun v => business v && v.sellsKindTaxableIfRetailed)⟩
structure Seller where
  sellerMakingRetail : Bool
  auctionRetailOrBusinessSalesForUse : Bool
  raceMeetingForClaimedHorse : Bool
  departmentRegardsPrincipalAsRetailer : Bool
  carrierForNewspaper : Bool
  priceToConsumer : Nat
def identity (q : Seller) :=
  if q.carrierForNewspaper then some ("publisher or distributor",q.priceToConsumer)
  else if q.departmentRegardsPrincipalAsRetailer then some ("designated principal",q.priceToConsumer)
  else if q.sellerMakingRetail || q.auctionRetailOrBusinessSalesForUse || q.raceMeetingForClaimedHorse
  then some ("seller or operator",q.priceToConsumer) else none
def retailer : Article "CA:6015" := ⟨direct (fun _ : Seller => true) identity⟩
def frequent : Article "CA:6019" :=
  ⟨direct (fun x : Bool × Nat × Nat => x.1 && x.2.1+x.2.2 > 2)
     (fun _ => "retailer including fiduciary sales within twelve months")⟩
def auction : Article "CA:6006.6" :=
  ⟨direct (fun x : Bool × Bool × Nat => x.1 || x.2.1) (fun (_,_,successfulBid) => successfulBid)⟩
def armedExchange : Article "CA:6021" :=
  ⟨direct (fun x : Bool × Bool × Nat => x.1 && !x.2.1) (fun x => x.2.2)⟩
def wheels : Article "CA:6022" :=
  ⟨direct (fun _ : Bool × Bool => true) (fun (is415,is670) => (is670,is415))⟩

structure Movement where
  day : Date
  resaleOfTPPInOrdinaryBusiness : Bool
  keptHereFromRetailer : Bool
  exerciseOwnerRightOrLesseePossession : Bool
  transportedForSoleUseOutsideOrIncorporatedAndSent : Bool
  federalRealImprovementHereContract : Bool
  counterfeitMarkOrSpecifiedLabel : Bool
  qualifiedOffenseConvictionSeller : Option Date
  qualifiedOffenseConvictionPurchaser : Option Date
def enhanced (x : Movement) (d : Option Date) :=
  x.counterfeitMarkOrSpecifiedLabel && d.any (fun t => t.valid && t.stamp ≥ x.day.stamp)
def deficiencyDay (t : Date) := Procedure.months (Procedure.monthEndAfter t 1) 12
def consumerSale (x : Movement) :=
  enhanced x x.qualifiedOffenseConvictionSeller || x.federalRealImprovementHereContract ||
    !x.resaleOfTPPInOrdinaryBusiness
def actualUse (x : Movement) (storage : Bool) :=
  enhanced x x.qualifiedOffenseConvictionPurchaser ||
    (!x.resaleOfTPPInOrdinaryBusiness && !x.transportedForSoleUseOutsideOrIncorporatedAndSent &&
      (if storage then x.keptHereFromRetailer else x.exerciseOwnerRightOrLesseePossession))
def federalContract : Article "CA:6007.5" :=
  ⟨direct Movement.federalRealImprovementHereContract (fun _ => "retail; include gross receipts or price")⟩
def keep : Article "CA:6008" :=
  ⟨direct (fun x : Movement => x.day.valid) (fun x => actualUse x true)⟩
def use25 : Article "CA:6009" :=
  ⟨direct (fun x : Movement => x.day.valid && x.day.year ≤ 2026) (fun x => actualUse x false)⟩
def onwardOnly : Article "CA:6009.1" :=
  ⟨direct Movement.transportedForSoleUseOutsideOrIncorporatedAndSent
    (fun x => (actualUse x true,actualUse x false))⟩
def conviction : Article "CA:6009.2" :=
  ⟨direct (fun x => enhanced x x.qualifiedOffenseConvictionPurchaser)
     (fun x => (true,true,x.qualifiedOffenseConvictionPurchaser.map deficiencyDay))⟩
theorem conviction_overrides (x : Movement) (h : enhanced x x.qualifiedOffenseConvictionPurchaser) :
    actualUse x true = true ∧ actualUse x false = true := by simp [actualUse,h]
theorem exported (x : Movement) (dest : x.transportedForSoleUseOutsideOrIncorporatedAndSent)
    (no : enhanced x x.qualifiedOffenseConvictionPurchaser = false) : actualUse x false = false := by
  simp [actualUse,dest,no]
end TaxLaw.Shops
