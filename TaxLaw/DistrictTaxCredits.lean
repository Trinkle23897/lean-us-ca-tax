import TaxLaw.DistrictSaleTerms
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

-- List each state-administered ordinance touching the sale or use
-- once. Only ordinances sharing a finite use-tax credit need be
-- ordered by enactment date.
structure DistrictInvoice where
  purchase : DistrictPurchase
  earlier : List TaxDistrict
  district : TaxDistrict
  later : List TaxDistrict
  deriving Repr, ToJson, FromJson
def overlappingDistricts (x : DistrictInvoice) := x.earlier ++ (x.district :: x.later)
def digitalUseWaiver (r : RetailSiteOrder) :=
  !r.salesTaxAtIssue && districtDigitalParty r == .retailerAfterWaiver
def effectiveUseSite (r : RetailSiteOrder) : Option LocationEffect :=
  r.sale.useEvent.map fun e =>
    if digitalUseWaiver r then waiverPlace r else locationEffect (rightLocation e)
def canTaxDistrictSale (q : DistrictPurchase) :=
  let r := q.order
  retailSourceAvailable r && r.salesTaxAtIssue && !q.validResaleCertificate &&
    !q.partOneSalesExemption && !q.exemption6366Or6366_1 &&
    districtDigitalParty r != .buyerSelfAssessWithPermit &&
    (stateSaleLocation r.sale != some .outsideCalifornia ||
      districtDigitalParty r == .retailerAfterWaiver)
def districtSaleApplies (q : DistrictPurchase) (d : TaxDistrict) :=
  let o := districtOrder q d true
  districtOpenOn d q.order.sale.date && canTaxDistrictSale q &&
    o.sellerInsideOriginSitus && !Local.transExempt o (districtDefinition q d)
def saleMillionths (q : DistrictPurchase) (d : TaxDistrict) :=
  if districtOpenOn d q.order.sale.date && canTaxDistrictSale q
  then Local.originNum (districtOrder q d true) (districtDefinition q d) else 0
def usedInDistrict (q : DistrictPurchase) (d : TaxDistrict) :=
  let r := q.order
  let use := (effectiveUseSite r).any (includesSite d)
  let intended := if digitalUseWaiver r then use else q.forUseHere.any d.sites.contains
  districtOpenOn d r.sale.date && r.sale.sellerIsRetailer && (stateSaleLocation r.sale).isSome &&
    r.sale.useEvent.any (fun e => districtOpenOn d e.date && civilDay r.sale.date ≤ civilDay e.date) &&
    intended && use
def exemptDistrictUse (q : DistrictPurchase) (d : TaxDistrict) :=
  let r := q.order
  q.partOneUseExemption || q.exemption6366Or6366_1 ||
    q.onlyPreparatoryActsForSubsequentExclusiveUseOutsideTaxingDistricts ||
    r.digital.any (fun a => a.insurerArticleXIII28 || directDigitalUseExcluded r.salesTaxAtIssue ⟨r.sale,a⟩) ||
    (districtDefinition q d).qualifyingNonfuelAircraftUse || protectsFixedAmount q d false
def activeOriginRates (x : DistrictInvoice) :=
  ((overlappingDistricts x).map (fun d => if districtSaleApplies x.purchase d then d.ppm else 0)).sum
def activeUseRates (x : DistrictInvoice) :=
  ((overlappingDistricts x).map (fun d => if usedInDistrict x.purchase d then d.ppm else 0)).sum

-- Regulation 1823(b). A same-ordinance transaction already taxed at
-- sale is exempt from use tax. Its payment cannot also offset another
-- ordinance. Other origin payments can offset a higher destination levy.
def useBeforeCredit (x : DistrictInvoice) (d : TaxDistrict) : Nat :=
  let q := x.purchase
  if usedInDistrict q d && !exemptDistrictUse q d && !districtSaleApplies q d &&
      (activeOriginRates x < activeUseRates x || q.validResaleCertificate)
  then Local.useNum (districtOrder q d false) (districtDefinition q d) else 0
def eligibleDistrictCredit (x : DistrictInvoice) :=
  ((overlappingDistricts x).map fun d =>
    if districtSaleApplies x.purchase d && !usedInDistrict x.purchase d
    then d.paidOnOriginCents * 1000000 else 0).sum
def districtMustCollect (q : DistrictPurchase) (d : TaxDistrict) :=
  let r := q.order
  let party := districtDigitalParty r
  r.sale.sellerIsRetailer && !q.directCertificate.any retailerUseCertificateRelief &&
    party != .buyerSelfAssessWithPermit &&
    (digitalUseWaiver r || (!relievedDigitalRetailer r.sale &&
      Local.collects (districtOrder q d false) (districtDefinition q d)))
def districtUseOrdered (x : DistrictInvoice) :=
  let due := (overlappingDistricts x).filter fun d => useBeforeCredit x d > 0
  let amount := eligibleDistrictCredit x
  amount == 0 || amount ≥ (due.map (useBeforeCredit x)).sum ||
    (due.zip due.tail).all (fun (a,b) => civilDay a.enacted < civilDay b.enacted)
def coherentDistrictInvoice (x : DistrictInvoice) :=
  let r := x.purchase.order
  let districts := overlappingDistricts x
  r.sale.date.valid && r.sale.date.year ≥ 2025 && excludedSalesTaxes r.price ≤ r.price.billedCents &&
    !x.purchase.fixed.any (fun f => !f.entered.valid || !f.priceOrRentFixedOn.valid) &&
    districtDigitalParty r != .requireReview &&
    !(canTaxDistrictSale x.purchase && locationNeedsReview (some (regionalRetailPlace false r))) &&
    districts.all fun d =>
      districtDatesGood d && standardDistrictRate d.ppm &&
      (districts.filter (fun k => d.levyId == k.levyId)).length == 1
def usableDistrictCredits (x : DistrictInvoice) :=
  let r := x.purchase.order
  coherentDistrictInvoice x && districtUseOrdered x && !locationNeedsReview (effectiveUseSite r) &&
    !r.sale.useEvent.any (fun e => !e.date.valid || civilDay e.date < civilDay r.sale.date) &&
    (overlappingDistricts x).all (fun d =>
      d.paidOnOriginCents ≤ (saleMillionths x.purchase d + 999999)/1000000)
def retailerAndDistrictBill (x : DistrictInvoice) (d : TaxDistrict) :=
  (districtMustCollect x.purchase d,useBeforeCredit x d)

-- Local.net and applyCredits operate on natural numbers. Here their
-- inputs and outputs are measured in millionths of one cent. Only
-- districtMoney renders these units as a monetary result.
def netAtDistrict (x : DistrictInvoice) :=
  let earlierDue := (x.earlier.map (useBeforeCredit x)).sum
  let (collect,liability) := retailerAndDistrictBill x x.district
  Local.net collect liability (eligibleDistrictCredit x - earlierDue)
theorem focal_district_allocates_tax (x : DistrictInvoice) :
    let b := netAtDistrict x
    b.creditCents + b.retailerMustCollectCents + b.purchaserSelfReportsCents =
       useBeforeCredit x x.district := Local.row_accounted _ _ _
theorem earlier_ordinances_get_paid (earlier later : List (Bool × Nat)) (paid : Nat) :
    Local.applyCredits paid (earlier ++ later) =
      Local.applyCredits paid earlier ++
      Local.applyCredits (paid - (earlier.map Prod.snd).sum) later := by
  induction earlier generalizing paid with
  | nil => simp [Local.applyCredits]
  | cons a xs ih =>
    obtain ⟨collect,bill⟩ := a
    simp [Local.applyCredits, ih, Nat.sub_sub]
theorem focal_district_credit_is_single (x : DistrictInvoice) :
    let balances := Local.applyCredits (eligibleDistrictCredit x)
       ((overlappingDistricts x).map (retailerAndDistrictBill x))
    (balances.map Local.Balance.creditCents).sum =
        min (eligibleDistrictCredit x) ((overlappingDistricts x).map (useBeforeCredit x)).sum ∧
      netAtDistrict x ∈ balances := by
  dsimp only
  constructor
  · simpa [List.map_map,retailerAndDistrictBill,Function.comp_def] using
      Local.credit_once ((overlappingDistricts x).map (retailerAndDistrictBill x)) (eligibleDistrictCredit x)
  · rw [overlappingDistricts,List.map_append,earlier_ordinances_get_paid]
    apply List.mem_append_right
    simp [retailerAndDistrictBill,Local.applyCredits,netAtDistrict,List.map_map,Function.comp_def]
end TaxLaw.StateProcedureLaw
