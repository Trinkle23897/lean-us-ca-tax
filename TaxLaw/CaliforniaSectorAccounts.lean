import TaxLaw.MarketEntries
import TaxLaw.EquipmentRecovery
import TaxLaw.QuarterReceipts
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
/-- Allocate a finite yearly account in statutory order, returning the unused balance. -/
def cappedReleases (available : Nat) : List Nat → List Nat × Nat
  | [] => ([],available)
  | cap::caps =>
    let a := min available cap
    let rest := cappedReleases (available-a) caps
    (a::rest.1,rest.2)

theorem earmark_conservation (caps : List Nat) (fund : Nat) :
    (cappedReleases fund caps).1.sum + (cappedReleases fund caps).2 = fund := by
  induction caps generalizing fund with
  | nil => simp [cappedReleases]
  | cons n ns ih =>
    have h := ih (fund - min fund n)
    simp only [cappedReleases,List.sum_cons]
    omega

structure CaliforniaBusinessExcises where
  compensationCents : Nat := 0
  taxCollectionsCents : Nat := 0
  annualAvailable : Nat := 0
  priorOneTimeDraw : Nat := 0
  selectedAllocation : Nat := 0
  schoolPurpose : Nat := 0
  agencyAppropriated : Nat := 0
  approvedIndexBP : Nat := 10000
  grossPerLocalAgencyCents : List Nat := []
  subscribersOnly : Bool := false
  tangibleCable : Bool := false
  closedCircuit : Bool := false
  antennaOrEducation : Bool := false
  regulatedTransmissionCompany : Bool := false
  ownsOrControlsService : Bool := false
  manufacturer : Bool := false
  dealer : Bool := false
  vendor : Bool := false
  subjectRetailReceipts : Bool := false
  documentedOutOfStateSellerAttribution : Bool := false
  fundAppropriated : Bool := false
  revokedTaxRegistration : Bool := false
  revokedTaxPermit : Bool := false
  restored : Bool := false
  verifiedArrearsPaid : Bool := false
  taxComplianceConfirmed : Bool := false
  paymentOfReinstatementFee : Bool := false
  refund55221 : Bool := false
  machine : Option StateTrade.Rental := none
  retail : Option HistoricalLevies.Quarter := none
  deriving Repr, FromJson, ToJson

structure SectorReceipts where
  rental : Option StateTrade.Estimate
  tv : Bool
  netSubscriptionsCents : Nat
  stateAndLocalTV : Option (Nat × List Nat × Nat)
  localRetailer : Bool
  quarter : Option HistoricalLevies.Taxes
  reserved : List Nat
  remainder : Nat
  promotionLimit : Nat
  reportEnd : Option California.Date
  notify : Bool
  compliance : Bool
  deriving Repr, DecidableEq, ToJson

def fileSectorTaxes (x : CaliforniaBusinessExcises) : SectorReceipts :=
  let tv := x.ownsOrControlsService && !x.regulatedTransmissionCompany &&
    StateTrade.television x.subscribersOnly x.tangibleCable x.closedCircuit x.antennaOrEducation
  let receipts := StateTrade.televisionBasis x.compensationCents x.taxCollectionsCents
  let tvPercent := if tv && x.taxCollectionsCents ≤ x.compensationCents then
     StateTrade.quarterAmounts receipts x.grossPerLocalAgencyCents else none
  let participant := x.manufacturer || x.dealer || x.vendor
  let attributed := x.documentedOutOfStateSellerAttribution && x.retail.any (fun p => p.day.stamp ≥ 20251001)
  let indexed (x0 : Nat) := DRD.ratio x.approvedIndexBP 10000 x0
  let caps := ([75000000,50000000,15000000,15000000,2500000,2500000].map indexed) ++
     [min (indexed 1000000) (1000000 - x.priorOneTimeDraw)]
  let (used,remaining) := cappedReleases x.annualAvailable caps
  { rental := x.machine.bind (fun u => (StateTrade.readContract u).toOption)
    tv := tv
    netSubscriptionsCents := receipts
    stateAndLocalTV := tvPercent
    localRetailer := participant && attributed
    quarter := (x.retail.filter fun q => q.day.valid && q.day.stamp ≥ 20240701 && participant && (x.subjectRetailReceipts || attributed)).bind (fun p => (HistoricalLevies.tax p).toOption)
    reserved := used
    remainder := remaining
    promotionLimit := min (used[x.selectedAllocation]?.getD 0) x.agencyAppropriated / 20
    reportEnd := (x.retail.filter (fun t => t.day.valid && t.day.year ≥ 2024)).map (fun t => HistoricalLevies.quarterLast t.day)
    notify := participant && (x.revokedTaxRegistration || x.revokedTaxPermit || x.restored)
    compliance := x.verifiedArrearsPaid && x.taxComplianceConfirmed && x.paymentOfReinstatementFee }

def applyFileSectorTaxes (x : CaliforniaBusinessExcises) := some (fileSectorTaxes x)
def quarterFund (cents : Nat) : CaliforniaBusinessExcises :=
  {retail := some (HistoricalLevies.totals cents),vendor := true,subjectRetailReceipts := true,
   machine := some (StateTrade.machine 740),annualAvailable := 75400000,fundAppropriated := true}

theorem sector_quarter_boundary :
    (fileSectorTaxes (quarterFund 499999)).quarter.map (·.retailExciseCents) = some 0 ∧
    (fileSectorTaxes (quarterFund 500000)).quarter.map (·.retailExciseCents) = some 44000 ∧
    (fileSectorTaxes (quarterFund 500000)).reserved[1]? = some 400000 := by decide +kernel

def businessExcise31202Rows (x : CaliforniaBusinessExcises) : TradeRows :=
  let v := fileSectorTaxes x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.machine.isSome],
   [centProjection v.rental (fun z => z.basisCents)],
   [ok (x.machine.any (fun z => StateTrade.qualified z))],
   [ok (x.machine.any (fun z => z.principalHeavyEquipmentRental))],
   [ok (x.machine.any (fun z => [532412,532310].contains z.naics2012))]]

def businessExcise35001Rows (x : CaliforniaBusinessExcises) : TradeRows :=
  let v := fileSectorTaxes x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[ok v.tv],
   [countIf v.tv x.grossPerLocalAgencyCents.length],
   [ok (x.subscribersOnly && x.closedCircuit && !x.antennaOrEducation)],
   [ok (x.tangibleCable && !x.regulatedTransmissionCompany)],
   [ok x.ownsOrControlsService],
   [ok x.subscribersOnly],
   [pay v.tv v.netSubscriptionsCents]]

def businessExcise35003Rows (x : CaliforniaBusinessExcises) : TradeRows :=
  let v := fileSectorTaxes x

  [[fractionProjection v.stateAndLocalTV (fun z => (Int.ofNat z.1,10000))],
   [fractionProjection v.stateAndLocalTV (fun z => (Int.ofNat z.2.1.sum,10000))],
   [traceIf v.tv "Quarterly submission, remittance to local agencies and examination"]]

def businessExcise36001Rows (x : CaliforniaBusinessExcises) : TradeRows :=
  let v := fileSectorTaxes x
  let ok (b : Bool) := traceIf b "Applicable"
  let atSale := v.quarter.isSome

  List.flatten
    [[[ok atSale],
      [ok atSale],
      [traceIf x.retail.isSome "California Department of Tax and Fee Administration"],
      [ok atSale],
      [ok x.manufacturer],
      [centProjection x.retail (fun z => z.totalSection6012Cents)],
      [centProjection x.retail (fun z => z.officialBuyerExemptionCents)],
      [ok x.dealer],
      [centProjection x.retail (fun z => z.officialBuyerExemptionCents)],
      [ok x.subjectRetailReceipts]],
     List.replicate 3 [ok v.localRetailer],
     [[dateIf true ⟨2025,10,1⟩]]]

def businessExcise36005Rows (x : CaliforniaBusinessExcises) : TradeRows :=
  let v := fileSectorTaxes x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let reserved (k : Nat) := val x.fundAppropriated (v.reserved[k]?.getD 0)
  let program (k : Nat) := ok (x.fundAppropriated && x.schoolPurpose == k && v.reserved[1]?.getD 0 > 0)

  [[val true x.annualAvailable],
   [ratioIf true x.approvedIndexBP 10000],
   [val true v.reserved.sum],
   [reserved 0],
   [reserved 1],
   [program 0],
   [program 1],
   [program 2],
   [program 3],
   [reserved 2],
   [reserved 3],
   [reserved 4],
   [reserved 5],
   [reserved 6],
   [val true v.remainder],
   [val x.fundAppropriated v.promotionLimit]]

def businessExcise36021Rows (x : CaliforniaBusinessExcises) : TradeRows :=
  let v := fileSectorTaxes x
  let ok (b : Bool) := traceIf b "Applicable"

  [[centProjection x.retail (fun z => z.officialBuyerExemptionCents)],
   [ok (v.quarter.any (fun z => z.belowLimit))]]

def businessExcise36031Rows (x : CaliforniaBusinessExcises) : TradeRows :=
  let v := fileSectorTaxes x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[centProjection v.quarter (fun z => z.retailExciseCents)],
   [day (v.quarter.map (fun z => z.returnAndPayByNominal))]]

def businessExcise36034Rows (x : CaliforniaBusinessExcises) : TradeRows :=
  let v := fileSectorTaxes x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.reportEnd],
   [traceIf x.retail.isSome "Additional interagency authority for tax administration"]]

def businessExcise36038Rows (x : CaliforniaBusinessExcises) : TradeRows :=
  let v := fileSectorTaxes x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.notify],
   [ok x.revokedTaxRegistration],
   [ok x.revokedTaxPermit],
   [ok x.restored]]

def businessExcise36039Rows (x : CaliforniaBusinessExcises) : TradeRows :=
  let v := fileSectorTaxes x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val x.revokedTaxRegistration 50],
   [ok (x.revokedTaxRegistration && v.compliance)],
   [ok x.refund55221]]

def earmarkedStateExcisesCalcRule (k : String) (x : CaliforniaBusinessExcises) : Option (Resolution SectorReceipts) := do
  guard (["CA:31202@RTC31202.20175052","CA:35001@RTC35001.19635","CA:35003@RTC35003.19635","CA:36001@RTC36001.20251724","CA:36005@RTC36005.202567180","CA:36021@RTC36021.20232317","CA:36031@RTC36031.20232317","CA:36034@RTC36034.20232317","CA:36038@RTC36038.20232317","CA:36039@RTC36039.20232317"].contains k)
  let r ← applyFileSectorTaxes x
  return .onlyWhen true r r

theorem earmarkedStateExcisesCalc_exact (k : String) (x : CaliforniaBusinessExcises) (r : SectorReceipts) :
    resolve (earmarkedStateExcisesCalcRule k) x = some r ↔ permits (earmarkedStateExcisesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive EarmarkedStateExcisesQuestion where
  | businessExcise31202 (facts : CaliforniaBusinessExcises)
  | businessExcise35001 (facts : CaliforniaBusinessExcises)
  | businessExcise35003 (facts : CaliforniaBusinessExcises)
  | businessExcise36001 (facts : CaliforniaBusinessExcises)
  | businessExcise36005 (facts : CaliforniaBusinessExcises)
  | businessExcise36021 (facts : CaliforniaBusinessExcises)
  | businessExcise36031 (facts : CaliforniaBusinessExcises)
  | businessExcise36034 (facts : CaliforniaBusinessExcises)
  | businessExcise36038 (facts : CaliforniaBusinessExcises)
  | businessExcise36039 (facts : CaliforniaBusinessExcises)
  deriving Repr, ToJson, FromJson

def earmarkedStateExcisesPlan : EarmarkedStateExcisesQuestion → Plan TradeEffect
  | .businessExcise31202 x => ⟨"CA:31202@RTC31202.20175052",businessExcise31202Rows x⟩
  | .businessExcise35001 x => ⟨"CA:35001@RTC35001.19635",businessExcise35001Rows x⟩
  | .businessExcise35003 x => ⟨"CA:35003@RTC35003.19635",businessExcise35003Rows x⟩
  | .businessExcise36001 x => ⟨"CA:36001@RTC36001.20251724",businessExcise36001Rows x⟩
  | .businessExcise36005 x => ⟨"CA:36005@RTC36005.202567180",businessExcise36005Rows x⟩
  | .businessExcise36021 x => ⟨"CA:36021@RTC36021.20232317",businessExcise36021Rows x⟩
  | .businessExcise36031 x => ⟨"CA:36031@RTC36031.20232317",businessExcise36031Rows x⟩
  | .businessExcise36034 x => ⟨"CA:36034@RTC36034.20232317",businessExcise36034Rows x⟩
  | .businessExcise36038 x => ⟨"CA:36038@RTC36038.20232317",businessExcise36038Rows x⟩
  | .businessExcise36039 x => ⟨"CA:36039@RTC36039.20232317",businessExcise36039Rows x⟩

abbrev earmarkedStateExcisesRule := readPlan earmarkedStateExcisesPlan
theorem earmarkedStateExcises_cases (k : String) (x : EarmarkedStateExcisesQuestion) (v : Judgments TradeEffect) :
    resolve (earmarkedStateExcisesRule k) x = some v ↔ permits (earmarkedStateExcisesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
