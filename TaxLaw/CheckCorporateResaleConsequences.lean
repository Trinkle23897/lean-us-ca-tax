import TaxLaw.CheckCorporateResaleEvidence
import TaxLaw.CheckCorporateHousing

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

/-- The individual issuing the certificate may be an officer or
    employee. Liability and the minimum penalty attach per purchase. -/
structure Misuse where
  gaveResaleCertificate : Bool
  knewAtPurchaseOfNoOrdinaryCourseResale : Bool
  retailerBuyingForResidentialRetailSale : Option NewHomeSale
  licensedHomeDealer : Bool
  useByHomeRetailerBeforeSale : RetailerUse
  mteAcquiredSolelyForLeasing : Bool
  mteLessorExemptFromUseTax : Bool
  issuesForFairRentalReportingOnly : Bool
  wouldOweWithoutCertificateCents : Nat
  personalGain : Bool
  evadeSellerPayment : Bool
  evadeOtherTaxPayment : Bool
  deriving Repr, ToJson, FromJson

def authorizedNonresale (x : Misuse) :=
  (x.mteAcquiredSolelyForLeasing && !x.mteLessorExemptFromUseTax && x.issuesForFairRentalReportingOnly) ||
    (consumerCertificate x.licensedHomeDealer x.useByHomeRetailerBeforeSale &&
     x.retailerBuyingForResidentialRetailSale.any fun s =>
      asResidence s .foundation18551 || asResidence s .residence18613)

def PersonalObligation (x : Misuse) :=
  x.knewAtPurchaseOfNoOrdinaryCourseResale ∧ x.gaveResaleCertificate ∧
   ¬(x.mteAcquiredSolelyForLeasing ∧ x.issuesForFairRentalReportingOnly ∧ ¬x.mteLessorExemptFromUseTax) ∧
   ¬∃ s, x.retailerBuyingForResidentialRetailSale = some s ∧
           PermittedBeforeSale x.licensedHomeDealer x.useByHomeRetailerBeforeSale ∧
           (ForOccupancy s .residence18613 ∨ ForOccupancy s .foundation18551)

structure IncorrectResale where
  taxDueToStateCents : Nat
  penaltyTenthsOfCent : Nat
  misdemeanorPunishableUnder7153 : Bool
  deriving Repr, ToJson, DecidableEq

def individualAccount (x : Misuse) : IncorrectResale :=
  if !x.gaveResaleCertificate || !x.knewAtPurchaseOfNoOrdinaryCourseResale || authorizedNonresale x
    then ⟨0,0,false⟩
  else
    let n := x.wouldOweWithoutCertificateCents
    let advantage := x.personalGain || x.evadeSellerPayment || x.evadeOtherTaxPayment
    ⟨n,if advantage then max 500000 n else 0,x.evadeSellerPayment⟩

def MisusePenalty (x : Misuse) (v : IncorrectResale) :=
  (¬PersonalObligation x ∧ v.taxDueToStateCents = 0 ∧
    v.penaltyTenthsOfCent = 0 ∧ ¬v.misdemeanorPunishableUnder7153) ∨
  (PersonalObligation x ∧ v.taxDueToStateCents = x.wouldOweWithoutCertificateCents ∧
    (v.misdemeanorPunishableUnder7153 ↔ x.evadeSellerPayment) ∧
    (if x.evadeSellerPayment ∨ x.evadeOtherTaxPayment ∨ x.personalGain then
       v.penaltyTenthsOfCent ≥ v.taxDueToStateCents ∧ v.penaltyTenthsOfCent ≥ 500*100*10 ∧
       (v.penaltyTenthsOfCent = v.taxDueToStateCents ∨ v.penaltyTenthsOfCent = 500*100*10)
     else v.penaltyTenthsOfCent = 0))

theorem separate_misdemeanor_and_minimum (x : Misuse) (v : IncorrectResale) :
    some (individualAccount x) = some v ↔ MisusePenalty x v := by
  have lawful : (!x.gaveResaleCertificate || !x.knewAtPurchaseOfNoOrdinaryCourseResale ||
                  authorizedNonresale x) ↔ ¬PersonalObligation x := by
    cases h : x.retailerBuyingForResidentialRetailSale <;>
     simp [PersonalObligation,authorizedNonresale,h,←residential_installation,←preinstallation_requires_license] <;> grind
  rcases v with ⟨n,m,b⟩
  simp only [individualAccount,MisusePenalty,lawful]
  simp
  grind

def falsePurchase : Misuse := ⟨true,true,none,false,.heldDemonstratedOrDisplayedForSale,
  false,false,false,500001,true,false,false⟩
def wrongCertificate := established "Certificate, knowledge and purpose at purchase"
  separate_misdemeanor_and_minimum falsePurchase

theorem intent_and_amount_boundaries :
    individualAccount falsePurchase = ⟨500001,500001,false⟩ ∧
    individualAccount {falsePurchase with wouldOweWithoutCertificateCents := 1,evadeSellerPayment := true}
      = ⟨1,500000,true⟩ ∧
    individualAccount {falsePurchase with personalGain := false} = ⟨500001,0,false⟩ ∧
    individualAccount {falsePurchase with mteAcquiredSolelyForLeasing := true,issuesForFairRentalReportingOnly := true}
      = ⟨0,0,false⟩ := by decide +kernel

/-- A layer is the quantity remaining as of this disposition. The
    other layer consists of goods not purchased with either status. -/
structure MixedStock where
  purchasedWithCertificate : Bool
  purchasedForOrdinaryCourseResale : Bool
  bothFungible : Bool
  commingledSoIdentityCannotBeDetermined : Bool
  remaining : SalesAct.Inventory
  saleRatherThanConsumption : Bool
  quantityRemoved : Nat
  deriving Repr, ToJson, FromJson

def PriorityStock (s : MixedStock) :=
  (s.purchasedForOrdinaryCourseResale ∨ s.purchasedWithCertificate) ∧
    s.commingledSoIdentityCannotBeDetermined ∧ s.bothFungible

def priorityLayer (s : MixedStock) :=
  s.bothFungible && s.commingledSoIdentityCannotBeDetermined &&
    (s.purchasedWithCertificate || s.purchasedForOrdinaryCourseResale)

def stockGap := "Quantity withdrawn exceeds the available pool"

def stockLayers (s : MixedStock) :=
  if priorityLayer s then
    finding stockGap (SalesAct.step s.remaining s.saleRatherThanConsumption s.quantityRemoved)
  else .outside

def StockOutflow (s : MixedStock) (v : SalesAct.Inventory × SalesAct.Inventory) :=
  v.1.resale + v.1.other = s.quantityRemoved ∧
  v.1.resale + v.2.resale = s.remaining.resale ∧
  v.1.other + v.2.other = s.remaining.other ∧
  (if s.saleRatherThanConsumption then 0 < v.1.other → v.2.resale = 0 else
    0 < v.1.resale → v.2.other = 0)

def OrderedLayers (s : MixedStock) (y : Outcome (SalesAct.Inventory × SalesAct.Inventory)) :=
   (PriorityStock s ∧ Finding stockGap (StockOutflow s) y) ∨
   (¬PriorityStock s ∧ y = .outside)

theorem exhaust_resale_first_only_on_sales (s : MixedStock)
    (y : Outcome (SalesAct.Inventory × SalesAct.Inventory)) :
    stockLayers s = y ↔ OrderedLayers s y := by
  have h : priorityLayer s ↔ PriorityStock s := by
    simp [PriorityStock,priorityLayer]
    grind
  have v (w : SalesAct.Inventory × SalesAct.Inventory) :
      SalesAct.step s.remaining s.saleRatherThanConsumption s.quantityRemoved = some w ↔ StockOutflow s w := by
    have t := RetailTransactionsLaw.inventory_layers ⟨true,s.remaining,s.saleRatherThanConsumption,s.quantityRemoved⟩ w
    simp [RetailTransactionsLaw.moveStock,RetailTransactionsLaw.enoughForDraw] at t
    rw [t]
    unfold StockOutflow
    split <;> omega
  cases a : priorityLayer s <;> simp [stockLayers,OrderedLayers,←h,a,found v,eq_comm]

def stockMovements := rule OrderedLayers stockLayers exhaust_resale_first_only_on_sales
  ⟨false,true,true,true,⟨10,7⟩,false,12⟩

end TaxLaw.CheckCorporate
