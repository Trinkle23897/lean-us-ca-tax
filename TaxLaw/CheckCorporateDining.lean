import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.ArtMadeByMembers
import TaxLaw.YouthGroupPaperwork
import TaxLaw.VendingRolesAndBasis
import TaxLaw.FoodFreightAndHygiene
import TaxLaw.FoodServiceProviders

namespace TaxLaw.CheckCorporate
open StatutoryCheck
open SaleExemptionsLaw

def machineGap := "Actual machine sales of a specified kind, with unit price, number of sales and operator"
def coinSale := established machineGap machine_exceptions (Products.candies 26)
def lowUnitPrice := established machineGap (grants_consumer_status false) (Products.candies 25)
def libraryCopies := established machineGap (grants_consumer_status true) SaleExemptionsLaw.libraryCopies

def airCatering := established "Passenger meals, supplier and carrier" (statutory_meals "6359.1")
  (.air true true true true)
def schoolFood := established "§6359 food or meals, educational provider, student and admission charge"
  (statutory_meals "6363") (.school true true .marinaCampgroundOrRV)
def faithGathering := established "Religious organization, fundraising event and actual use of receipts"
  (statutory_meals "6363.5") (.worship true true true)
def residentMeals := established "Residents' or patients' consumption, facility and applicable authority"
   licensed_housing (communityMeal true)
def homeDelivered := established "Nonprofit volunteer provider and eligible homebound recipient"
   (statutory_meals "6363.7") (.delivered true true)
def veteransGathering := established "Nonprofit veterans' organization, purpose of event and actual use of funds"
   (statutory_meals "6363.8") (.veteran true true true)

def foodFreightGap := "Contents, commercial carriage of human food, item and final packaging"
def iceForFood := established foodFreightGap (incidental_relief "6359.7") ⟨true,true,false,.iceOrDryIce⟩
def packedProduce := established foodFreightGap (incidental_relief "6359.8")
   ⟨true,true,true,.carbonDioxide false⟩

def infantGoods := established "Design, production, processing or packaging for children's use"
   (family_goods true) (needed (.diapers true))
def menstrualGoods := established "Product, primary design and labeling"
   (family_goods false) (needed (.napkin true false))

def roleOfNonprofit (n : String) (sample : Products.Seller) :=
  established "Organization, purpose of sale, recipients, disposition of earnings and consideration"
    (sales_organization n) sample

def serviceFlag := roleOfNonprofit "6359.3" (.flag true true true)
def commemorativeBracelets := roleOfNonprofit "6360" (.warBracelet true true true)
def memorialPoppy := roleOfNonprofit "6360.1" (.lapelPin true true)
def yearbooks := roleOfNonprofit "6361.5" (.yearbook true true)
def elderlyFood := roleOfNonprofit "6374" (.elderly true true 500 500)
def condoDining := roleOfNonprofit "6376.5" (.commonKitchen true true 62)

def youthEvent := established "Type of youth organization, event, retail license, merchandise and profits"
   at_the_event (booth false)
def clientArtwork := established "Exempt organization, maker, art, intermittent sales and price per item"
   joint_federal_status (artsCenter false)

theorem vending_threshold :
    fractionDue (Products.candies 25) = some .consumer ∧
    fractionDue (Products.candies 26) = some (.retailer 33) := by decide +kernel

end TaxLaw.CheckCorporate
