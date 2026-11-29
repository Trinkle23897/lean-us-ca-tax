import TaxLaw.TaxCommittee
import TaxLaw.ShippingTaxes
namespace TaxLaw.AgencyFunds
open SourceReading Procedure Merchants Lean
open SpecialExcise (Petroleum charge42)
def hazardous42 (x : Petroleum) :=
 if !x.covered2025 || x.establishedPriorTaxSameProduct then 0 else 17*x.gallons
def spill42 (x : Petroleum) :=
 if !x.covered2025 || x.establishedPriorTaxSameProduct then 0
 else 9*x.gallons - 42*x.validSpillCreditCents
theorem disjoint_components (x : Petroleum) : hazardous42 x + spill42 x = charge42 x := by
 unfold hazardous42 spill42 charge42; split <;> rfl
theorem credit_does_not_cross (x : Petroleum) (other : Nat) :
 hazardous42 {x with validSpillCreditCents := other} = hazardous42 x := rfl
/-- Recognized receipts and transfers use a single unit throughout. Rates in
 §4611 discussions use 42nds of a cent, the PCORTF annual sums use dollars. -/
structure HighwayReceipts where
  section4041NotD4081NotBCExcludingTrainsUnreducedBy6426 : Nat
  section4051or4071or4481 : Nat
  allocatedToAirportAndOtherIneligibleAmounts : Nat
  preCutoffLiability : Bool
  received : Date
  effectiveNonExceptedStop : Bool
def timely (r : HighwayReceipts) :=
 r.received.stamp < 20281001 || (r.preCutoffLiability && r.received.stamp<20290701)
def highwayBase (r : HighwayReceipts) :=
  r.section4051or4071or4481 + r.section4041NotD4081NotBCExcludingTrainsUnreducedBy6426 -
    r.allocatedToAirportAndOtherIneligibleAmounts
def yearly (year net34B : Nat) : Option Nat :=
  if year<2010 || year>2029 then none
  else if year<2012 then some (if year==2010 then 10000000 else 50000000)
  else if year==2012 then some 150000000
  else if year<2020 then some (150000000+net34B)
  else ([275500000,285000000,293500000,311500000,320000000,338000000,
     355500000,363500000,381000000,399000000][year-2020]?).map (·+net34B)
def researchRevenue (y net transfer1183 : Nat) (unauthorized : Bool) :=
 if unauthorized then some 0 else (yearly y net).map (·+transfer1183)
def trueUp (estimated actual : Nat) : Int := (actual:Int)-estimated
theorem exact_transfer (e a : Nat) : (e:Int) + trueUp e a = a := by unfold trueUp; omega
def recognized (purpose : String) := onFacts (fun receivedAtTreasury : Nat => (purpose,receivedAtTreasury))
def trustCode : Article "US:9500" :=
  ⟨Checkoff.shortName "Trust Fund Code of 1981"⟩
def blackLung : Article "US:9501" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
   let (received4121,chapter42B,creditedB2) := q
   ("Black Lung Disability Trust Fund", received4121+chapter42B,creditedB2))⟩
def airport : Article "US:9502" :=
  ⟨direct (fun p : Nat × Nat × Nat × Bool => !p.2.2.2)
   (fun (s4041c404342614271,s4081EligibleAviationLessB,estimatedCivilPenalties,_stopE) =>
    ("Airport and Airway Trust Fund",s4041c404342614271+s4081EligibleAviationLessB+estimatedCivilPenalties))⟩
def highway : Article "US:9503" :=
  ⟨direct (fun q : HighwayReceipts =>
     q.received.valid && q.received.year≥2025 && timely q && !q.effectiveNonExceptedStop) highwayBase⟩
def boating : Article "US:9504" :=
  ⟨direct (fun p : Date × Bool × Nat × Nat => p.1.stamp≥19841001 && !p.2.1)
    (fun (_receipt,_stopD,section4161a,specifiedDuties) => ("Sport Fish Restoration and Boating",section4161a+specifiedDuties))⟩
def ports : Article "US:9505" :=
  ⟨recognized "4461 receipts to Harbor Maintenance Trust Fund."⟩
def inland : Article "US:9506" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (s4042,otherFinancingComponent) := q
    ("Inland Waterways Trust Fund",s4042-otherFinancingComponent))⟩
def hazardous : Article "US:9507" :=
  ⟨onFacts hazardous42⟩
def storage : Article "US:9508" :=
  ⟨direct (fun p : Bool × Nat × Nat × Nat × Nat => !p.1)
   (fun (_stopE,combined4041d4081B,excludedDieselBoat,lust4042,solidWasteRecovery) =>
      combined4041d4081B-excludedDieselBoat+lust4042+solidWasteRecovery)⟩
def spill : Article "US:9509" :=
  ⟨onFacts spill42⟩
def vaccineFund : Article "US:9510" :=
  ⟨direct (fun p : Nat × Nat × Bool => !p.2.2)
    (fun (receipts4131,decreaseChapter1,_stopB3) => receipts4131-decreaseChapter1)⟩
def patientOutcomes : Article "US:9511" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Bool => researchRevenue q.1 q.2.1 q.2.2.1 q.2.2.2)⟩
def transfers : Article "US:9601" :=
  ⟨onFacts (fun q : Nat × Nat => ("At least monthly. Adjust later payments.",trueUp q.1 q.2))⟩
def manage : Article "US:9602" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Nat × Nat × Nat =>
    let (balance,needed,originalIssue,issuePrice,marketPrice,interestAndProceeds) := q
    ("Consult trustees and report annually. Invest only in interest-bearing US obligations.",
      balance-needed, if originalIssue then issuePrice else marketPrice,marketPrice,interestAndProceeds))⟩
structure DepositCheck where
  wholeBarrels2025 : Nat
  establishedPriorTaxSameProduct : Bool
  spillCreditApprovedCents : Nat
  estimatedSuperfundTransferCents : Nat
  estimatedSpillTransferCents : Nat
  liableIfFirstTaxCreditAndMatchingTreasuryReceiptYearConfirmed : Bool
  deriving Repr,ToJson,FromJson
structure TrustResult where
  chargeCents : Nat
  superfundCents : Nat
  spillCents : Nat
  laterSuperfundAdjustmentCents : Int
  laterSpillAdjustmentCents : Int
  deriving Repr,DecidableEq,ToJson
def checkDeposit (q : DepositCheck) : Except String TrustResult :=
 if !q.liableIfFirstTaxCreditAndMatchingTreasuryReceiptYearConfirmed then
   .error "Verify qualifying 2025 amount, year, credit entitlement and actual receipts."
 else
   let x : Petroleum := ⟨true,q.establishedPriorTaxSameProduct,q.wholeBarrels2025*42,q.spillCreditApprovedCents⟩
   let a := hazardous42 x / 42
   let b := spill42 x / 42
   .ok ⟨charge42 x / 42,a,b,trueUp q.estimatedSuperfundTransferCents a,trueUp q.estimatedSpillTransferCents b⟩
def barrels (creditedCents : Nat) (second : Bool) : DepositCheck :=
  ⟨1000,second,creditedCents,17000,9000,true⟩
end TaxLaw.AgencyFunds
