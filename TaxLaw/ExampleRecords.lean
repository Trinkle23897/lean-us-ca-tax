import TaxLaw.OrderToReturn
namespace TaxLaw.GoodsLaw
open Lean
open California (Date)
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def aug : Date := ⟨2025,8,1⟩
def device : Object := ⟨true,[.seen,.touched]⟩
def tradeCase : Occupation := ⟨.individual,true,true,true,device,true,false⟩
def workOrder : EventList := ⟨device,true,[.workForConsumerWithSuppliedMaterials false false]⟩
def accessNew : Access := ⟨⟨2027,1,1⟩,(Shops.software false).product,true,⟨⟨false,[]⟩,true,[]⟩,
        false,true,false,true,false,true⟩
def remoteAddress (n := 90) : PlaceItem :=
  ⟨{Shops.software false n with date := ⟨2027,5,10⟩},true⟩
def vendorShift (n : Nat) : SalesAct.Digital :=
  ⟨2027,true,false,none,600000000,n,false,false,false,false,false⟩
def customization (year : Nat) : SoftwareOrder :=
  ⟨⟨year,1,15⟩,(Shops.software true).product,true,true,true⟩
def exampleRetention : DispositionFacts := retailFacts (watchOrder 0) 90000
def exampleDrop := {exampleRetention with deliveryToConsumerOrForRedeliveryByOwnerFormerOwnerFactorOrAgent := true}
def exampleExport :=
  {exampleRetention with activities := {exampleRetention.activities with purpose := .forLaterTransportSolelyOutside}}
def exampleLabel : DispositionFacts :=
    {exampleExport with forResaleAsTangibleInOrdinaryTrade := true,
                        claims := ⟨.illicit2318,some ⟨2025,12,2⟩,some ⟨2026,1,8⟩⟩}
def leaseTruck : Leases.Truck := ⟨true,24000,true,31,true,true⟩
def saleOfBusiness : Conveyed := ⟨.vehicle true false false,⟨true,true,some ⟨true,true⟩,false,true⟩⟩
def zooExchange : ZooTransfer := ⟨some 3,false,⟨false,true,false⟩,⟨false,false,true⟩,true,true,true⟩
def unitExample (foundation : Bool) : UnitFacts :=
   ⟨true,true,none,true,path foundation,true,false,true,true,16000000,0,20000000,true,true,false⟩
def fire : Volunteer := ⟨⟨2025,10,1⟩,true,false,true,true,true,true,10000000,9999999⟩
def leviesExample : MultiState :=
   ⟨aug,⟨6000,1250,2500,0⟩,[⟨priorTax true,500⟩,⟨priorTax false 1200,0⟩],true⟩
def allocationExample : Compliance :=
   ⟨.personal18501,2025,.requestedEditsBeforeApproval,10,true,⟨5056,34,5056,false,10,20⟩⟩
def reserveExample : SalesAct.Reserve := ⟨2024,true,1001,25000,1000,25000,false,10000,10000⟩
def atShow (here : Bool) : Collection :=
    {locationFacts (watchOrder 0) with nexus :=
        {Cases.outSeller 0 with representative := .onlyTradeShows 15 10000000 here}}
def buyYear (year : Nat) : BuyerYear :=
    ⟨year,false,false,false,false,10000000,[⟨1000000,true,false,false,false⟩]⟩
def deductibleLedger : Invoice := (saleBeforeUse false).invoice
def specialClaim : SalesAct.Debt :=
     {SalesAct.lenderCase true with claimed := ⟨2028,1,25⟩}
def chemicalElection : OptionToPay := ⟨⟨true,true,true,false,48000⟩,true⟩
def bill550 (b : Bool) : Transaction := ⟨aug,b,!b,30000,90000⟩
def filingElection : Election :=
   ⟨⟨.personal18501,true,2025,2025,2025,true,false,.tangible⟩,99999,false,11,true,true,true,false,true⟩
end TaxLaw.GoodsLaw
