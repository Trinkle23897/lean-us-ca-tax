import TaxLaw.DispositionWithHistory
import TaxLaw.AssetRules
import TaxLaw.LossReading

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Assets
namespace CapitalEvidence
deriving instance Repr, ToJson, FromJson for Work, Asset, HoldingEvent, LossReading.Item, LossReading.Year
end CapitalEvidence

structure AssetOnSale where
  facts : Asset
  predecessor : Bool := false
  fixedRate : Bool := false
  managesBorrowing : Bool := false
  otherRiskPrescribed : Bool := false
  relatedPerson : Bool := false
  deriving Repr, ToJson, FromJson

def AssetOnSale.lines (x : AssetOnSale) : List EstimateLine :=
  let p := x.facts
  let held := p.heldByTaxpayer
  let status := assetStatus false p
  let work := selfCreated false p && !music p
  let doc := p.governmentPublicationReceivedOtherThanAtPublicPriceOrReferenceBasis
  let index := p.commodityIndexCurrentObjectiveUncontrolledAndNotUnique
  let hedge := p.ordinaryBusinessPrimarilyManagingSpecifiedRisks
  let t := metTest
  [taxLine (held && status==some true) "Capital asset." ++ taxLine (held && status==some false) "Excluded from §1221."
      ++ missingEstimate (held && status.isNone) "Check hedge identification regulations.",
   t (p.inventoryOrOrdinaryCustomerSale && !music p),t p.depreciableOrRealUsedInTrade,t work,t (work && p.creatorOrBasisThroughCreator && !x.predecessor),
   t (work && p.addresseeOrBasisThroughAddressee && !x.predecessor),t (work && x.predecessor),
   t p.ordinaryTradeReceivable,t doc,t (doc && !x.predecessor),t (doc && x.predecessor),t (derivative p),
   t p.secretarySatisfiedUnconnected,t p.timelyNondealerRecord,t (hedge && p.timelyHedgeRecord),t p.ordinaryBusinessSupplies,
   t (derivative p),t p.regularCustomerCommodityDealer,t (index && !p.stockEntityInterestDebtOr1256),t index,
   t (index && x.fixedRate),t (index && !x.fixedRate),t index,t hedge,t (hedge && !x.managesBorrowing && !x.otherRiskPrescribed),
   t (hedge && x.managesBorrowing),t (hedge && x.otherRiskPrescribed),t status.isNone,t (hedge && !p.timelyHedgeRecord),
   t (!hedge && p.timelyHedgeRecord),t (music p),taxLine x.relatedPerson "Apply the related-person regulations."]

structure PeriodOnSale where
  event : HoldingEvent
  -- An effective acquisition date excludes the acquisition day. When time
  -- must be tacked, supply a date adjusted for gaps and overlapping periods.
  acquired : California.Date
  sold : California.Date
  effectiveWithCarriedTime : Option California.Date := none
  conversion : Bool := false
  division : Bool := false
  futuresSecurity : Bool := false
  divestiture : Bool := false
  deriving Repr, ToJson, FromJson

namespace PeriodOnSale
def long (x : PeriodOnSale) : Option Bool := do
  guard (x.acquired.valid && x.sold.valid && x.acquired.stamp≤x.sold.stamp)
  match holding x.event with
  | .deemLong => return true
  | .fromExercise d =>
      guard (d.valid && d.stamp≤x.sold.stamp)
      return (ISO.afterMonths d 12).stamp≤x.sold.stamp
  | .includePeriod | .apply735b =>
      let d ← x.effectiveWithCarriedTime
      guard (d.valid && d.stamp≤x.acquired.stamp)
      return Markets.laterYear d x.sold
  | .noSpecialTreatment => return Markets.laterYear x.acquired x.sold

def lines (x : PeriodOnSale) : List EstimateLine :=
  let result := holding x.event
  let i : Nat := match x.event with
    | .exchangeIncluding1033or355 .. => 1
    | .referenceToOtherPerson .. => 4
    | .wash .. => 5
    | .distribution .. => 6
    | .exerciseRight .. => 7
    | .futuresCommodityOrSecurities .. => if x.futuresSecurity then 23 else 9
    | .death .. => 11
    | .transfer1040 .. => 15
    | .replacement1042or1043 .. => if x.divestiture then 21 else 20
    | .replacement1045or1397B .. => 22
    | .partnership => 24
    | .other => 0
  let withinYear := match x.event with | .death _ w | .transfer1040 _ w => w | _ => false
  let heirOrBasis := match x.event with | .death q _ | .transfer1040 q _ => q | _ => false
  let exercising := match result with | .fromExercise d => some d | _ => none
  let tackTime := fun j => taxLine (i==j && result== .includePeriod) "Include predecessor period."
  let given := fun j => taxLine (i==j && result== .deemLong) "Deemed held more than one year."
  let t := metTest
  let removed := taxLine true "Paragraph repealed."
  [taxLine (x.long==some true) "More than one year." ++ taxLine (x.long==some false) "One year or less."
    ++ missingEstimate x.long.isNone "Supply valid dates and the measured predecessor period.",
   tackTime 1,t (i==1 && x.conversion),t (i==1 && x.division),tackTime 4,tackTime 5,tackTime 6,
   quarterDate (exercising.any (·.valid)) (exercising.getD x.acquired),
   removed,tackTime 9,removed,t (i==11),t (i==11 && heirOrBasis),t (i==11 && withinYear),given 11,
   t (i==15),t (i==15),t (i==15 && withinYear),t (i==15 && heirOrBasis),given 15,
   tackTime 20,tackTime 21,tackTime 22,tackTime 23,numbers (i==24) 735]
end PeriodOnSale

structure TaxableSales where
  asset : AssetOnSale
  «period» : PeriodOnSale
  disposition : SaleHistory
  verifiedRecognizableCapitalAmount : Bool
  other : LossReading.Year
  deriving Repr, ToJson, FromJson

namespace TaxableSales
def booked (x : TaxableSales) : Option LossReading.Year := do
  guard (x.verifiedRecognizableCapitalAmount && x.asset.facts.heldByTaxpayer)
  guard (← assetStatus false x.asset.facts)
  let g ← x.disposition.now
  let k ← x.period.long
  return { x.other with items:=⟨true,k,g.toNat,(-g).toNat⟩::x.other.items }

def balance (x : TaxableSales) : Option LossReading.CapitalAccount := do
  let y ← x.booked
  let items := y.items.filter (·.saleOrExchangeOfCapitalAsset)
  return ⟨y.company,y.mfs,(items.map (·.gainInGrossIncome)).sum,
    (items.map (·.lossInTaxableIncome)).sum + if y.company then y.oldCompanyShort else 0⟩
def limitRows (x : TaxableSales) :=
  let a := x.balance
  let firm := a.any (·.company)
  let person := a.isSome && !firm
  let n := (a.map LossReading.limited).getD 0
  [baseLine firm n,baseLine person n ++ missingEstimate a.isNone "Check basis, character and recognized amounts.",
   baseLine person (if x.other.mfs then 1500 else 3000),
   baseLine person ((a.map fun c=>c.saleOrExchangeLosses-c.saleOrExchangeGains).getD 0)]
def totals (x : TaxableSales) := x.booked.map fun y => LossReading.annualTerms y y.company
def lines (x : TaxableSales) : List EstimateLine :=
  let i := x.booked.bind fun y=>y.items.head?
  let short := i.any fun s=> !s.moreThanOneYear
  let long := i.any (·.moreThanOneYear)
  let gain := (i.map (·.gainInGrossIncome)).getD 0
  let loss := (i.map (·.lossInTaxableIncome)).getD 0
  let t := x.totals
  let n := fun f=>knownDollars (t.map f)
  [metTest t.isSome ++ missingEstimate t.isNone "Check capital characterization, holding period and included amounts.",
   baseLine short gain,baseLine short loss,baseLine long gain,baseLine long loss,n (·.shortGain),n (·.shortLoss),
   n (·.longGain),n (·.longLoss),n (·.capitalGainNetIncome),n (·.netCapitalLoss),n (·.netCapitalGain)]
end TaxableSales

def plainSecurity : AssetOnSale :=
  {facts:=⟨true,false,false,.uncategorized,false,false,false,false,false,false,false,false,false,false,false,false,false⟩}
def afterOneYear (day : Nat) : PeriodOnSale :=
  {event:= .other,acquired:=⟨2024,4,3⟩,sold:=⟨2025,4,day⟩}
def lossAfterTransfer (price day : Nat) : TaxableSales :=
  ⟨plainSecurity,afterOneYear day,saleAfterGift price,true,⟨[⟨true,true,0,5300⟩],false,false,0⟩⟩

theorem basis_to_capital_loss :
    ((lossAfterTransfer 6000 3).totals.map (·.shortLoss))=some 1000 ∧
    ((lossAfterTransfer 6000 4).totals.map (·.longLoss))=some 6300 ∧
    ((lossAfterTransfer 6000 4).balance.map LossReading.limited)=some 3000 ∧
    ((lossAfterTransfer 8000 3).totals.map (·.netCapitalLoss))=some 2300 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
