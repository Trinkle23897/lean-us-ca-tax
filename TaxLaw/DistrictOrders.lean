import TaxLaw.DistrictCode
namespace TaxLaw.Local
open SourceReading Procedure Merchants Lean
def boardFeeDistrict : Article "CA:7273" :=
  ⟨direct (fun x : Nat × Nat × Nat × Int => x.2.1 ≤ x.2.2.1 && x.2.2.1 > 0)
    (fun approvedCostWeightsAdjustment =>
      let (fee,weight,allWeights,currentAndTwoPriorNet) := approvedCostWeightsAdjustment
      (((fee*weight : Nat) : Int)+currentAndTwoPriorNet*allWeights,4*allWeights))⟩

-- One origin and any number of overlapping destination levies.
-- Credit is from documented transactions tax or reimbursement actually paid.
structure District where
  enacted : Date
  operative : Date
  ratePPM : Nat
  physicalOrOtherDistrictNexus : Bool
  shipDeliverOrParticipateWithin : Bool
  qualifyingAutoVesselAircraftRegisteredHere : Bool
  qualifyingNonfuelAircraftUse : Bool
  deriving Repr, FromJson, ToJson
structure Order where
  sellerAndPurchaserBoundToFixedAmountFrom : Option Date
  anyPartyMayTerminateOnNoticeForThisPeriod : Bool
  sellerInsideOriginSitus : Bool
  qualifyingShipmentForOutsideUseOrDocumentedDelivery : Bool
  authorizedExclusiveNonfuelCarrierPrincipallyOutsideOrigin : Bool
  aggregatePriorSalesCaliforniaCents : Nat
  aggregateCurrentSalesCaliforniaCents : Nat
  taxableBaseCents : Nat
  deriving Repr, FromJson, ToJson
def obligated (x : Order) (d : District) := !x.anyPartyMayTerminateOnNoticeForThisPeriod &&
  x.sellerAndPurchaserBoundToFixedAmountFrom.any (fun day => civilDay day < civilDay d.operative)
def transExempt (x : Order) (d : District) :=
  obligated x d || x.qualifyingShipmentForOutsideUseOrDocumentedDelivery ||
    x.authorizedExclusiveNonfuelCarrierPrincipallyOutsideOrigin
def numerator (x : Order) (d : District) := x.taxableBaseCents*d.ratePPM
def originNum (x : Order) (d : District) :=
  if x.sellerInsideOriginSitus && !transExempt x d then numerator x d else 0
def districtTransactions : Article "CA:7261" :=
  ⟨asRule ⟨(fun p : Order × District => p.1.sellerInsideOriginSitus),
    fun p => transExempt p.1 p.2,fun p => numerator p.1 p.2,fun _ => 0⟩⟩
def useNum (x : Order) (d : District) :=
  if d.qualifyingNonfuelAircraftUse || obligated x d then 0 else numerator x d
def collects (x : Order) (d : District) := d.qualifyingAutoVesselAircraftRegisteredHere ||
  (d.shipDeliverOrParticipateWithin && (d.physicalOrOtherDistrictNexus ||
    California.Sales.economicNexusCents x.aggregatePriorSalesCaliforniaCents x.aggregateCurrentSalesCaliforniaCents))
theorem nexus_alone (x : Order) (d : District)
    (p : d.shipDeliverOrParticipateWithin = false) (v : d.qualifyingAutoVesselAircraftRegisteredHere = false) :
    collects x d = false := by simp [collects,p,v]
theorem can_cancel (x : Order) (d : District) (t : x.anyPartyMayTerminateOnNoticeForThisPeriod) :
    obligated x d = false := by simp [obligated,t]

structure Balance where
  liabilityCents : Nat
  creditCents : Nat
  retailerMustCollectCents : Nat
  purchaserSelfReportsCents : Nat
  deriving Repr, ToJson, DecidableEq
def net (collect : Bool) (bill paid : Nat) : Balance :=
  ⟨bill,min bill paid,if collect then bill-paid else 0,if collect then 0 else bill-paid⟩
def applyCredits (paid : Nat) : List (Bool × Nat) → List Balance
  | [] => []
  | (collect,bill)::xs => net collect bill paid :: applyCredits (paid-bill) xs
def useBalances (x : Order) (ds : List District) (paid : Nat) :=
  applyCredits paid (ds.map fun d => (collects x d,useNum x d/1000000))
def exactOrder (x : Order) (ds : List District) :=
  (ds.zip ds.tail).all (fun (a,b) => civilDay a.enacted < civilDay b.enacted) &&
    ds.all (fun d => useNum x d % 1000000 == 0)
def districtUse : Article "CA:7262" :=
  ⟨direct (fun q : Order × List District × Nat => exactOrder q.1 q.2.1)
     (fun p => useBalances p.1 p.2.1 p.2.2)⟩
theorem row_accounted (seller : Bool) (bill paid : Nat) :
    (net seller bill paid).creditCents + (net seller bill paid).retailerMustCollectCents +
      (net seller bill paid).purchaserSelfReportsCents = bill := by
  cases seller <;> simp [net] <;> omega
theorem credit_once (ds : List (Bool × Nat)) (paid : Nat) :
    ((applyCredits paid ds).map Balance.creditCents).sum = min paid (ds.map Prod.snd).sum := by
  induction ds generalizing paid with
  | nil => simp [applyCredits]
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    simp only [applyCredits,List.map_cons,List.sum_cons,net,ih]
    omega
end TaxLaw.Local
