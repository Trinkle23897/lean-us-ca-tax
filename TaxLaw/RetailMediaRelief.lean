import TaxLaw.FoodSalesAndMeals
import TaxLaw.DigitalProductElements
import TaxLaw.DigitalCertificatesAndCredit

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
structure SerialEdition where
  edition : Products.Paper
  publisherItself501c3 : Bool
  twelveMonthIssuesAdAndTotalArea : List (List (Nat × Nat))
  deriving Repr, ToJson, FromJson
def testedEdition (s : SerialEdition) : Products.Paper :=
  {s.edition with
    publisherOrPurchaser501c3 := s.publisherItself501c3 || s.edition.publisherOrPurchaser501c3,
    publisherNoAdvertisingOrAdRevenue := s.publisherItself501c3 && s.edition.publisherNoAdvertisingOrAdRevenue,
    any12MonthsMajorityAbove90PctAds := s.edition.any12MonthsMajorityAbove90PctAds ||
      s.twelveMonthIssuesAdAndTotalArea.any fun w =>
        letI : Decidable (Products.excessiveAdvertising w) := by unfold Products.excessiveAdvertising; infer_instance
        decide (Products.excessiveAdvertising w)}
def printedIssueRows (src : String) (s : SerialEdition) : Plan RegionalEffect :=
  let p := testedEdition s
  let complete := s.twelveMonthIssuesAdAndTotalArea.all fun w =>
    w.all (fun (ad,area) => ad ≤ area && area > 0)
  let covered := complete && Products.coversIssues p
  let check := seek (!complete) "Check issue areas and 12-month windows."
  let a := retailCriterion
  if src == "6362.7" then
    ⟨src,[retailExempt (covered && p.free) ++ check,
      retailExempt (covered && Products.periodical p && p.soldOnSubscriptionMailedOrCarrier),
      a (complete && Products.periodical p)]⟩
  else
    let cheap := 10*p.printingCost < p.periodDues
    ⟨src,[retailExempt (complete && issueSubjectTo true p) ++ check,a (byAssociation p),
      a (p.publisherOrPurchaser501c3 && p.memberDuesOrContributor),a p.publisherNoAdvertisingOrAdRevenue,
      a (p.nonprofitDistributionForMembership && cheap),a p.nonprofitDistributionForMembership,a cheap]⟩

def masterPriceRows (src : String) (s : MasterSound) : Plan RegionalEffect :=
  let total := masterGrant s
  let ok := total.isSome
  ⟨src,[regionalRow ok "Exempt receipts and otherwise taxable tangible elements, respectively." ++
      regionalAmount ok (total.getD 0) ++ regionalAmount ok (s.grossCents-total.getD 0) ++
      seek (s.recordingIndustrySoundMaster && !ok) "Check studio billing breakdown.",
    regionalRow true "Apply recording-industry definitions.",retailCriterion s.recordingIndustrySoundMaster,
    regionalRow ok "Exclude artistic, copyrightable and intangible services even if ordinarily sale expenses." ++
      regionalAmount ok s.artisticCopyrightAndIntangibleServicesCents,
    regionalRow s.paidToRecordingStudio "Sound transmitted mechanically or electronically to a reproduction medium."]⟩
def mailDirectoryRows (src : String) (p : Bool × Bool × Nat) : Plan RegionalEffect :=
  let (namesAddressesForMail,printedOrDeviceForPrinting,contractMaximumUses) := p
  let m := namesAddressesForMail && printedOrDeviceForPrinting
  ⟨src,[retailExempt (publicationsAt src (.addresses m (contractMaximumUses == 1)) == some .exemptBoth),retailCriterion m]⟩

structure SoftwareRights where
  product : SoftwareFacts
  rightToReproduce : Bool
  distributeCopiesToOthersForConsideration : Bool
  electronicService : Bool
  chieflyProviderEffort : Bool
  effortBeganAfterRequest : Bool
  providerSoftwareCloudUseOrAccess : Bool
  deriving Repr, ToJson, FromJson
def softwareRightRows (src : String) (x : SoftwareRights) : Plan RegionalEffect :=
  let p := x.product
  let ok := GoodsLaw.inEdition true p.on && Shops.digital (softwareProduct p)
  let day := startsOn true ⟨2027,1,1⟩
  if src == "6362.4" then
    let a := ok && x.rightToReproduce && x.distributeCopiesToOthersForConsideration
    ⟨src,[retailExempt a ++ regionalRow a "Concurrent copy permitted. Tangible medium incidental.",day]⟩
  else
    let a := publicationsAt src (.service p.on.year x.chieflyProviderEffort x.effortBeganAfterRequest x.providerSoftwareCloudUseOrAccess)
    ⟨src,[retailExempt (ok && x.electronicService && a == some .exemptBoth),
      retailCriterion x.chieflyProviderEffort,retailCriterion x.effortBeganAfterRequest,
      regionalRow x.providerSoftwareCloudUseOrAccess "Cloud software use or access right excluded.",day]⟩

def offshoreSoftwareRows (src : String) (p : ExportedRight × Bool) : Plan RegionalEffect :=
  let (x,usedDepartmentAlternative) := p
  let r := digitalExport x
  let digital := GoodsLaw.inEdition true x.soldOn && Shops.digital x.item
  let online := applicableExport x && !x.item.access.carriedOnPhysicalStorage
  let row := fun b => regionalRow (online && b)
  let granted := online && x.solelyOutsideOrInterstateForeign
  let back := online && (firstSale x).isSome
  let mixed := granted && x.distinctConcurrentProductUsedHere.isSome
  let report := online && (otherUse x).isSome
  ⟨src,[retailExempt granted ++ seek (digital && r.isNone) "Confirm date of first California use.",
    row (!(paperOnFile x)) "Seller bears proof." ++ row (paperOnFile x) "Prescribed certificate shifts burden.",
    row (paperOnFile x && x.acceptedInGoodFaith) "Seller relieved of sales tax and use tax collection.",
    row back "Purchaser liable for sales tax at California use on purchaser's cost." ++
      startsOn back (x.firstInStateUse.getD x.soldOn) ++ regionalAmount back x.purchaserCost,
    row mixed "May certify eligible products separately in a mixed transaction.",
    row report "Report and pay use tax for distinct products used here." ++ regionalAmount report ((otherUse x).getD 0),
    regionalRow digital "Department may authorize or require fair alternative methods, including concurrent licenses.",
    regionalRow (digital && usedDepartmentAlternative) "Section 6406 credit disabled.",
    regionalRow digital "Department may prescribe forms and certificates.",
    regionalRow (digital && x.item.access.carriedOnPhysicalStorage) "Physical storage media excluded from this exemption.",
    startsOn true ⟨2027,1,1⟩]⟩

structure DigitalRetailCredit where
  product : SoftwareFacts
  retailSaleHere : Bool
  stateSalesTax : Nat
  localSalesTax : Nat
  districtSalesTax : Nat
  salesTaxPaidByRetailerAtSaleToOtherStateLocalOrDC : Nat
  periodicLeaseMeasureHere : Bool
  partMeasuredByEarlierLeasePeriods : Nat
  deriving Repr, ToJson, FromJson
inductive StateRetailOffset where
  | useTax (q : GoodsLaw.MultiState) (authorizedDigitalMethodUsed : Bool)
  | salesTax (q : DigitalRetailCredit) (authorizedDigitalMethodUsed : Bool)
  deriving Repr, ToJson, FromJson
def offsetRequest : StateRetailOffset → MethodElection
  | .useTax q used => ⟨⟨q,false,false,0,0⟩,used⟩
  | .salesTax q used =>
    let m := softwareProduct q.product
    let claim : GoodsLaw.MultiState := ⟨q.product.on,⟨q.stateSalesTax,q.localSalesTax,q.districtSalesTax,0⟩,
      [],q.periodicLeaseMeasureHere⟩
    ⟨⟨claim,true,q.retailSaleHere && Shops.digital m && Shops.onLine m && !m.access.carriedOnPhysicalStorage,
     q.salesTaxPaidByRetailerAtSaleToOtherStateLocalOrDC,q.partMeasuredByEarlierLeasePeriods⟩,used⟩
def stateRetailCredit (newer : Bool) (p : StateRetailOffset) : Option (Option GoodsLaw.Relief) :=
  let x := offsetRequest p
  if newer then methodTaxCredit x
  else
    let z := x.credit.claim
    if !z.firstInState.valid || z.firstInState.year ≥ 2027 || x.credit.forRetailSale ||
        !z.distinctTaxesOnSamePurchase.all (fun t => t.tax.paidOn.valid && t.partOnPeriodicRentForEarlierPeriod ≤ t.tax.cents)
    then none
    else some (some (.useShares (VehicleFlow.distribute (GoodsLaw.levies z.coveredLeviesOnUse) (GoodsLaw.pool z))))
def retailOffsetRows (src : String) (later : Bool) (p : StateRetailOffset) : Plan RegionalEffect :=
  let x := (offsetRequest p).credit
  let a := stateRetailCredit later p
  let amount := a.getD none
  let useShares := match amount with | some (.useShares v) => some v | _ => none
  let sale := match amount with | some (.saleAmount v) => some v | _ => none
  let v := useShares.getD ⟨0,1,0,0,0,0⟩
  let share := fun (n : Nat) => measured useShares.isSome ((n : Rat)/v.denominator)
  let first := seek a.isNone "Check edition, payment dates and lease-period amounts." ++
    regionalRow (a == some none) "Credit precluded by §6372(e) alternative method." ++
    regionalRow useShares.isSome "Use credit total, Chapter 3, local, district, and former §37021 shares." ++
    regionalAmount useShares.isSome v.allowed ++ share v.chapter3 ++ share v.local1point5 ++
    share v.district1point6 ++ share v.other37021
  let excluded := if x.forRetailSale then x.partOfSalesAmountForEarlierLeasePeriods else
    (x.claim.distinctTaxesOnSamePurchase.filter (fun t => PurchaseTax.allowedBefore x.claim.firstInState t.tax)).foldl
      (fun n t => n+t.partOnPeriodicRentForEarlierPeriod) 0
  let lease := amount.isSome && x.claim.periodicRentalHere
  let last := regionalRow lease "Exclude prior-period lease tax." ++ regionalAmount lease excluded
  if later then ⟨src,[first,regionalRow sale.isSome "Credit against combined sales taxes." ++
    regionalAmount sale.isSome (sale.getD 0),last,startsOn true ⟨2027,1,1⟩]⟩
  else ⟨src,[first,last]⟩

def magazinePrint (cost : Nat) : SerialEdition :=
  ⟨newsletter cost,false,[[(90,100),(91,100),(0,100),(91,100)]]⟩
def sellerOffset (used : Bool) : StateRetailOffset :=
  .salesTax ⟨serviceContract,true,6000,1250,2500,10000,true,500⟩ used
theorem media_and_lease_credits :
    issueSubjectTo true (testedEdition (magazinePrint 999)) = true ∧
    issueSubjectTo true (testedEdition (magazinePrint 1000)) = false ∧
    issueSubjectTo false (testedEdition {(magazinePrint 999) with
      twelveMonthIssuesAdAndTotalArea := [[(91,100),(91,100),(0,100),(91,100)]]}) = false ∧
    stateRetailCredit true (sellerOffset false) = some (some (.saleAmount 9500)) ∧
    stateRetailCredit true (sellerOffset true) = some none ∧
    stateRetailCredit false (sellerOffset false) = none := by decide +kernel
end TaxLaw.StateProcedureLaw
