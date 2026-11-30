import TaxLaw.UseTaxDealerBranches
import TaxLaw.QualifiedPurchases
import TaxLaw.DistinctPayments
import TaxLaw.PublicPurpose

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

structure UseReceiptLedger where
  assessedUseCents : Nat
  separateStatePayments : Nat
  order : Option DealerOrder
  authorizedAndDeemedRetailer : Bool
  prescribedReceipt : Bool
  referredCents : Nat
  aircraftOrVesselThroughBroker : Bool
  collectedAsTaxByBroker : Nat
  brokerReceiptObtainedAndRetained : Bool
  amountsDisjoint : Bool
  deriving Repr, ToJson, FromJson
def sellerEngagement (p : DealerOrder) : Option Bool := do
  let x := retailerOrder p
  let v ← SalesAct.variant x
  let _ ← salesCollection v p
  return SalesAct.engaged x v
def receiptDemands (p : UseReceiptLedger) : GoodsLaw.Demands :=
  let engaged := p.authorizedAndDeemedRetailer || p.order.bind sellerEngagement == some true
  ⟨p.assessedUseCents,p.separateStatePayments,engaged,p.prescribedReceipt,p.referredCents,
   p.aircraftOrVesselThroughBroker,p.collectedAsTaxByBroker,p.brokerReceiptObtainedAndRetained,p.amountsDisjoint⟩
def buyerUseDebt (p : UseReceiptLedger) : Option Nat := do
  let amounts ← GoodsLaw.debts (receiptDemands p)
  guard (amounts.1 == 0 || !p.prescribedReceipt || p.referredCents == 0 ||
    p.authorizedAndDeemedRetailer || (p.order.bind sellerEngagement).isSome)
  return amounts.1
def receiptReliefRows (src : String) (p : UseReceiptLedger) : Plan RegionalEffect :=
  let a := buyerUseDebt p
  let q := GoodsLaw.separateRelease (receiptDemands p)
  ⟨src,[regionalRow a.isSome "Residual buyer use tax after discharge." ++
      regionalAmount a.isSome (a.getD 0) ++ seek a.isNone "Reconcile payments and retailer authorization or §6203 engagement.",
    regionalRow (VehicleFlow.brokerRelease q) "Payment to broker and retained receipt discharge the buyer.",
    regionalRow p.aircraftOrVesselThroughBroker "Broker owes §6204 debt." ++
      regionalAmount p.aircraftOrVesselThroughBroker (VehicleFlow.brokerDebt q)]⟩

structure UniversityCarLoan where
  retailerMotorLoanToEmployee : Bool
  ucWithChancellorApproval : Bool
  csuWithPresidentApproval : Bool
  exclusiveUse : Bool
  independenceFromAutoBusinessShown : Bool
  fairRentCentsAndRatePPM : List (Nat × Nat)
  deriving Repr, ToJson, FromJson
def loanAssessment (p : UniversityCarLoan) :=
  let tax := (p.fairRentCentsAndRatePPM.map (fun (a,r) => (a*r + 500000) / 1000000)).sum
  GoodsLaw.college ⟨p.retailerMotorLoanToEmployee,p.ucWithChancellorApproval,p.csuWithPresidentApproval,
    p.exclusiveUse,p.independenceFromAutoBusinessShown,tax⟩
def loanTaxRows (src : String) (p : UniversityCarLoan) : Plan RegionalEffect :=
  let a := loanAssessment p
  let listed := !p.fairRentCentsAndRatePPM.isEmpty
  let row := regionalRow
  ⟨src,[row a.isSome "Lending retailer liable as on a fair-rent lease over entire period." ++
      regionalAmount (a.isSome && listed) (a.getD 0) ++ seek (a.isSome && !listed) "Provide rent and rate by period.",
    row p.exclusiveUse "Employee's exclusive use.",
    row (p.ucWithChancellorApproval || p.csuWithPresidentApproval) "University approval.",
    row p.independenceFromAutoBusinessShown "Independent of business awards."]⟩

structure AnnualPurchaser where
  purchases : GoodsLaw.BuyerYear
  itemTaxCentsAfterCredits : List Nat
  deriving Repr, ToJson, FromJson
def returnUseAmount (p : AnnualPurchaser) : Option Nat := do
  let items := p.purchases.distinctItems
  guard (items.length == p.itemTaxCentsAfterCredits.length)
  return ((items.zip p.itemTaxCentsAfterCredits).map (fun (i,a) => if PurchaseTax.reported i > 0 then a else 0)).sum
def buyerRegistrationRows (src : String) (future : Bool) (p : AnnualPurchaser) : Plan RegionalEffect :=
  let q := p.purchases
  let r := GoodsLaw.registerBuyer future q
  let registered := r.any Option.isSome
  let filing := (r.bind id).getD (⟨0,0,0⟩,0)
  let counted := (GoodsLaw.annually q).untaxedSubjectCostsExcludingChapter3_5Cents
  let due := returnUseAmount p
  let row := fun b => regionalRow (r.isSome && b)
  let measure := if future then q.annualGrossReceiptsFromBusiness else counted
  let threshold := if future then decide (measure ≥ 10000000) else decide (measure > 1000000)
  let change := if future then startsOn true ⟨2029,1,1⟩ else dueOn true ⟨2028,12,31⟩
  ⟨src,[row registered "Register with business names, locations and other required information on prescribed form." ++
      seek r.isNone "Check applicable version and calendar year.",
    row registered "Article 1 applies. Report preceding year's sales price and remit use tax." ++
      dueOn registered filing.1 ++ regionalAmount registered filing.2 ++
      regionalAmount (registered && due.isSome) (due.getD 0) ++ seek (registered && due.isNone) "Match tax amounts to purchases.",
    row registered "Qualified purchaser.",row q.sellerPermitRequired "Seller permit obligation excludes purchaser.",
    row q.retailerRegistrationRequired "§6226 registration obligation excludes purchaser.",
    row q.holderDirectPermit "§7051.3 direct payment holder excluded.",
    row threshold "Annual threshold met." ++ regionalAmount r.isSome measure,
    row q.otherwiseRegistered "Other use tax registration excludes purchaser.",
    row (q.distinctItems.any (·.vehicleVesselOrAircraftChapter3_5)) "Exclude vehicle, vessel and aircraft purchases.",
    change]⟩
def tradeBuyer (year : Nat) : AnnualPurchaser :=
  ⟨⟨year,false,false,false,false,10000000,
    [⟨990000,true,false,false,false⟩,⟨10001,true,false,false,true⟩,⟨5500000,true,true,false,false⟩]⟩,
    [71775,725,398750]⟩
def documentedRetailUse : UseReceiptLedger :=
  ⟨500,100,some (marketplaceOrder true),false,true,400,false,0,false,true⟩
theorem purchase_discharge_and_reasonable_belief :
    buyerUseDebt documentedRetailUse = some 0 ∧
    buyerUseDebt {documentedRetailUse with order := some (marketplaceOrder false)} = some 400 ∧
    buyerUseDebt {documentedRetailUse with order := none} = none ∧
    GoodsLaw.registerBuyer false (tradeBuyer 2028).purchases = some (some (⟨2029,4,15⟩,990000)) ∧
    returnUseAmount (tradeBuyer 2028) = some 71775 ∧
    GoodsLaw.registerBuyer true (tradeBuyer 2029).purchases = some (some (⟨2030,4,15⟩,990000)) := by decide +kernel

end TaxLaw.StateProcedureLaw
