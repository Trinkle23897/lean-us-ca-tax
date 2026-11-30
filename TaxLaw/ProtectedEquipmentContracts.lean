import TaxLaw.IndustrySaleClasses

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
structure LeaseOption where
  leaseOrSubleaseSigned : Date
  scheduledEnd : Date
  bought : Date
  optionInThatLeaseExercised : Bool
  publicTransportationBuyerClassUnderLawAtEntry : Bool
  qualifiedEquipmentClassUnderLawAtEntry : Bool
  metSaleLeasebackTermsAtEntry : Bool
  deriving Repr, ToJson, FromJson
def optionAtEntry (p : LeaseOption) :=
  p.publicTransportationBuyerClassUnderLawAtEntry && p.qualifiedEquipmentClassUnderLawAtEntry && p.metSaleLeasebackTermsAtEntry
def optionTiming (p : LeaseOption) :=
  p.leaseOrSubleaseSigned.valid && p.leaseOrSubleaseSigned.stamp < 20090101 &&
    p.bought.valid && 20090101 ≤ p.bought.stamp && p.bought == p.scheduledEnd
def equipmentOptionRows (src : String) (p : LeaseOption) : Plan RegionalEffect :=
  ⟨src,[retailExempt (optionTiming p && optionAtEntry p && p.optionInThatLeaseExercised),
    retailCriterion (optionAtEntry p),retailCriterion (p.leaseOrSubleaseSigned.valid && p.leaseOrSubleaseSigned.stamp < 20090101),
    regionalRow true "Use the public transportation equipment and purchaser definitions effective at lease entry.",
    startsOn true ⟨2009,1,1⟩]⟩

structure FixedLeaseOrPurchase where
  invoice : ContractInvoice
  base : Nat
  continuingSaleWithLessorBound : Bool
  continuingPurchaseWithLesseeBoundAndPossessionOrExercise : Bool
  continuingPurchase : Bool
  deriving Repr, ToJson, FromJson
def contractPeriodOK (law : Increase) (q : FixedLeaseOrPurchase) :=
  let c := q.invoice
  let f := c.facts
  (scheduleDate f.contractDate).valid && (scheduleDate f.atDate).valid &&
    (law != .july1993 || f.atDate < 19940101) && increaseActive law f && obligation law c
def fixedTransactionRows (src : String) (law : Increase) (q : FixedLeaseOrPurchase) : Plan RegionalEffect :=
  let c := q.invoice
  let k := c.item
  let ok := contractPeriodOK law q
  let lease := k == .leaseContinuingSaleOrPurchase
  let lessor := lease && q.continuingSaleWithLessorBound
  let lessee := lease && q.continuingPurchaseWithLesseeBoundAndPossessionOrExercise
  let endable := regionalRow (canExit law c) "Notice right defeats binding obligation even if unexercised."
  if law == .quake then
    let five := fun b => measured (ok && b) ((c.amountOfPartTaxCents : Rat)/20)
    ⟨src,[five (!lease),five (lessor && (q.continuingPurchase || lessee)),endable]⟩
  else
    let tpp := k == .tppBoundAtFixedPrice
    let construction := k == .materialsOrFixturesFixedConstruction
    let category := tpp || construction || lessor || lessee
    let band := fun (active : Bool) rate =>
      let yes := ok && active
      let a := fun b => retailCriterion (yes && b)
      [rateOn (yes && category) rate q.base,a (tpp || construction),a tpp,a construction,endable,a lessor,a lessee]
    if law == .july1993 then ⟨src,band true 5000⟩
    else
      let f := c.facts
      let old := ok && f.formerlyExemptCategoryD
      ⟨src,band true 2500 ++ band f.still6051_2 5000 ++ band f.still6051_5 5000 ++
        [regionalRow (old && (tpp || lessor || lessee)) "Tax attributable to July 14, 1991 rate on previously exempt category." ++
         rateOn (old && (tpp || lessor || lessee)) f.july14Rate q.base,
         retailCriterion (old && tpp),retailCriterion (old && lessor),retailCriterion (old && lessee)]⟩
def oldConstruction (d : Nat) : FixedLeaseOrPurchase :=
  ⟨contractSample d,480000,false,false,false⟩
def busLeaseback : LeaseOption := ⟨⟨2008,5,1⟩,⟨2025,5,1⟩,⟨2025,5,1⟩,true,true,true,true⟩
theorem temporary_tax_and_lease_date :
    contractPeriodOK .quake (oldConstruction 19901231) = true ∧
    contractPeriodOK .quake (oldConstruction 19910101) = false ∧
    contractPeriodOK .july1993 (oldConstruction 19931231) = true ∧
    contractPeriodOK .july1993 (oldConstruction 19940101) = false ∧
    optionTiming busLeaseback = true ∧
    optionTiming {busLeaseback with leaseOrSubleaseSigned := ⟨2009,1,1⟩} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
