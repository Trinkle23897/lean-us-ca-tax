import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.CheckCorporateSalesDates
import TaxLaw.IsolatedTransfers
import TaxLaw.VendorClass
import TaxLaw.SpecialMerchandise

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

def tradeGap := "Transaction, property, parties, and their California activities"
def book : GoodsLaw.Object := ⟨true,[.seen,.felt]⟩

def tangibleGoods : Rule := established tradeGap GoodsLaw.by_sense book
def retailPerson : Rule := established tradeGap GoodsLaw.acts_as_a_unit (.residual true)
def withinCalifornia : Rule := established tradeGap GoodsLaw.federal_land ⟨true,true⟩

def printingOrder : GoodsLaw.EventList := ⟨book,true,[.workForConsumerWithSuppliedMaterials false false]⟩
def transferRule (purchase : Bool) : Rule :=
  established tradeGap (GoodsLaw.transfer_alternatives purchase) printingOrder

def hireContract : Rule :=
  established tradeGap GoodsLaw.nature_of_lease ⟨[1400,600],10,true,false,false,false⟩

def continuingHire : Rule := established tradeGap GoodsLaw.possession_here ⟨true,true,true,true⟩
def oneTruck : Leases.Truck := ⟨true,24000,true,31,true,true⟩

def transportation : Rule :=
  established tradeGap GoodsLaw.transport_category_or_component (.truck oneTruck)
def truckNotice : Rule :=
  established tradeGap GoodsLaw.tell_customer_designation_and_taxes oneTruck

def bidMeasure : Rule := established tradeGap GoodsLaw.levy_on_bid ⟨true,false,true,32000⟩
def toiletRental : Rule := established tradeGap GoodsLaw.must_use_rent ⟨true,true,true,25000⟩

def bookSeller : GoodsLaw.Occupation := ⟨.individual,true,true,true,book,true,false⟩
def tradeActivity : Rule := established tradeGap GoodsLaw.indirect_advantage bookSeller
def salesBusiness : Rule := established tradeGap GoodsLaw.never_retailed bookSeller
def salesInBankruptcy : Rule := established tradeGap GoodsLaw.more_than_two
  ⟨.individual, [⟨2024,11,1⟩,⟨2025,4,3⟩],[⟨2025,4,4⟩],true⟩

end TaxLaw.CheckCorporate
