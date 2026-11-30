import TaxLaw.ProductiveUseAndAnnualLimit
import TaxLaw.SpecifiedExemptionCertificates
import TaxLaw.PostproductionResearch

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
def factoryFundRows (p : IndustryReview) :=
  let f := p.annualAccounts
  let year := f.calendarYear
  let notice := financeNotice f
  let ok := validTransfer f
  let special := ok && notice.specialRevenueReportRequired
  let general := ok && notice.firstDayOfGeneralRevenueReport.isSome
  let b := p.purchase.forBuyer
  let isPower := b.tests.any (meetsIndustryMix energyGroup)
  let basic := permittedIndustry false b
  let agricultural := b.agriculturalTrade25128c1 && threeFactorTrade b
  let includeBuyer := special && year == p.purchase.day.year && factoryPerson p.purchase
  let mandatory := special && p.financeConcurrence
  let optional := notice.permissibleDiscretionaryTransfer
  let report := fun active s => regionalRow active s ++ dueOn active ⟨year+1,5,1⟩
  [regionalRow true "Finance estimates exemptions for each covered year or part year on the effective date.",
   report ok "CDTFA reports prior-year total allowed and comparison with estimate to Joint Legislative Budget Committee and Finance." ++
     seek (!ok) "Reconcile calendar year and amounts included in special report.",
   report special "Special revenue loss report to the same recipients.",
   regionalRow (includeBuyer && (isPower || (basic && agricultural))) "Include this person's exemptions in special report.",
   retailCriterion isPower,retailCriterion (basic && agricultural),retailCriterion basic,retailCriterion agricultural,
   report general "General revenue loss report. Period starts as follows." ++
     startsOn general (scheduleDate (notice.firstDayOfGeneralRevenueReport.getD 0)),
   regionalRow special "Mandatory Greenhouse Gas Reduction Fund to General Fund transfer with Finance concurrence. Exclude cancellations and refunds. Accrue to year of loss." ++
     dueOn special ⟨year+1,6,30⟩ ++ regionalAmount mandatory (mandatoryAmount f),
   regionalRow general "Additional discretionary transfer ceiling. Accrue proportionally to fiscal year of loss." ++
     dueOn general ⟨year+1,7,31⟩ ++ regionalAmount general (otherLimit f),
   regionalRow general "Budget Act amount prevails over Finance Director's selection." ++
     regionalAmount (general && optional.isSome) (optional.getD 0) ++
     seek (general && optional.isNone) "Discretionary amount exceeds ceiling.",
   regionalRow true "Revenue value is estimated General Fund revenue loss.",startsOn true ⟨2031,1,1⟩ ++ regionalRow true "Repeal."]
def factoryRows (src : String) (p : IndustryReview) : Plan RegionalEffect :=
  let x := p.purchase
  let b := x.forBuyer
  let k := x.asset
  let newEra := decide (2018 ≤ x.day.year)
  let year := inFactoryYear x
  let ok := checkedFactory x
  let eligible := ok && factoryTerms x
  let available := availableForFactory x
  let a := factoryRecovery x
  let diverted := a.firstDisqualifyingEvent.isSome
  let has := fun p => decide (minutesFor x p > 0)
  let doing := fun j => has (· == j)
  let r := retailCriterion
  let use := fun u => r (u && x.contractorImprovementIntegralOrResearchStorage.isNone && factoryUse x)
  let long := x.incomeOrFranchiseLifeAtLeastOneYear || x.deducted17201And17255Or24356
  let certified := x.purchaserGavePrescribedCertificate && x.sellerRetainedAndProducedOnRequest
  let building := capitalAsset x && (k matches .specialIntegralBuilding)
  let denied := regionalRow (year && personBarred newEra b) "Apportionment exclusion."
  let historical := reviewOldDeficiency p
  let barred := deficiencyPeriod historical
  let cancel := barred && requestedByJune historical
  let prior := priorFactoryClaims b x.day
  let excess := ok && year && a.excessAtPurchase > 0
  let back := ok && year && a.recoveredAtEvent > 0
  ⟨src,[regionalRow eligible "Initial eligible base and rate relief after cap, before later disqualification." ++
      regionalAmount eligible available ++ rateOn eligible (authorizedRate x.day) available ++
      seek (!ok) "Check purchase, usage schedule, prior claims and subsequent transactions.",
    use (has processJob),use (doing .research174),use (doing .maintainRepairMeasureOrTestProcessOrResearch),
    r (coveredConstruction x),use (newEra && has energyJob),
    regionalRow true "Apply activity, purchaser and asset definitions.",regionalRow true "Department is CDTFA.",
    r (doing .assembleForDifferentFunction),r (doing .generateNonconventionalPower),
    r (doing .transformForUltimateRetailOrImproveLifeOrFunction),r (primaryProduction x),
    r (has processJob) ++ regionalRow (doing .storeInputOffsite) "Offsite raw storage precedes process.",
    r (doing .changeCharacteristicsByPhysicalApplication),r (year && factoryPerson x),
    r (year && !newEra && permittedIndustry false b),r (year && newEra && permittedIndustry true b),
    denied,r (year && !newEra && personBarred false b),r (year && newEra && personBarred true b),
    r (capitalAsset x && !administrationPrimary x) ++
      seek (k matches .other) "Check unlisted property against nonexclusive definition.",r (k matches .machinery),
    r (capitalAsset x && (k matches .controls)),r (k matches .pollutionCompliant),
    r (!newEra && building),r (newEra && building),
    regionalRow (!capitalAsset x || administrationPrimary x) "Asset exclusions apply.",
    r ((k matches .consumable _) && !long),
    r ((k matches .furniture) || (k matches .inventory) || (k matches .extraction) || (k matches .finishedStorage)),
    r (administrationPrimary x),r (doing .refineNaturalResource),r (doing .research174),
    r (doing .gridStorageOrDistributionToConsumers) ++ regionalRow (doing .transmission) "Transmission excluded.",
    r long,regionalRow barred "No new deficiency or determination notice. Historical cancellation and refund by timely request." ++
      dueOn barred ⟨2018,6,30⟩ ++ regionalAmount cancel historical.unpaidIncludingPenaltiesAndInterest ++
      regionalAmount cancel historical.paidOnDetermination,
    r certified,reservedLocal,reservedRealignment ++ regionalRow true "Also exclude Local Revenue Fund 2011 share.",
    regionalRow (year && (available < x.costOrRental || diverted)) "Cap or first-year disqualification limits relief.",
    regionalRow (year && ok) "Prior calendar-year covered claims and remaining allowance." ++
      regionalAmount (year && ok) prior ++ regionalAmount (year && ok) (20000000000-prior),
    regionalRow (year && ok && diverted) "Exemption lost in first year.",
    regionalRow excess "Purchaser owes sales tax on excess deemed sold at purchase." ++
      startsOn excess x.day ++ regionalAmount excess a.excessAtPurchase ++
      deemedSaleAtCost back (x.firstRemovalConversionOrWrongUse.getD x.day) a.recoveredAtEvent ++
      regionalRow (excess || back) "Applicable interest also due." ++
      regionalRow eligible "Claimed base retaining exemption." ++ regionalAmount eligible a.retained ++
      seek (ok && year && !eligible && x.purchasedOnWrittenCertificateWithoutTax > 0)
        "Reconcile initial entitlement and remaining purchaser or seller exposure.",
    regionalRow (eligible && x.continuingSaleAndPurchaseIfRental == some true) "Partial relief applies to continuing lease rentals."] ++
    factoryFundRows p⟩

inductive EditingGear where
  | machineOrComponent | controlsIncludingSoftware | controlReplacement (lifeInMonths : Nat)
  | furnitureInventoryOrStorage | otherTangibleForCoveredActivity
  deriving Repr, ToJson, FromJson
inductive EditingUseChange where
  | removed (on : Date) | converted (on : Date) | otherIneligibleUse (on : Date)
  deriving Repr, ToJson, FromJson
def editingChangeDate : EditingUseChange → Date
  | .removed d | .converted d | .otherIneligibleUse d => d
structure FilmEquipment where
  price : GeneralSalesLayers
  prior512191ReceiptsOrNonprofitFundingAndTotal : Nat × Nat
  following512191ReceiptsOrFundingAndTotal : Nat × Nat
  asset : EditingGear
  firstYearFilmOrVideoEditingEffectsEtcInCAMinutes : Nat
  firstYearMaintenanceOrTestingSuchGearInCAMinutes : Nat
  administrationMarketingManagementMinutes : Nat
  allMinutes : Nat
  prescribedCertificateIncludingSalesPrice : Bool
  sellerSuppliedCopyToBoard : Bool
  purchasedOnWritingWithoutTax : Bool
  firstChange : Option EditingUseChange
  deriving Repr, ToJson, FromJson
def editingAsset : EditingGear → Bool
  | .controlReplacement n => n ≥ 12
  | .furnitureInventoryOrStorage => false
  | _ => true
def editingStudio (x : FilmEquipment) : ExpenseLaw.Studio :=
  let change := adverseInYear x.price.date (x.firstChange.map editingChangeDate)
  ⟨x.prior512191ReceiptsOrNonprofitFundingAndTotal,x.following512191ReceiptsOrFundingAndTotal,editingAsset x.asset,
   x.firstYearFilmOrVideoEditingEffectsEtcInCAMinutes+x.firstYearMaintenanceOrTestingSuchGearInCAMinutes,
   x.administrationMarketingManagementMinutes,x.allMinutes,
   x.prescribedCertificateIncludingSalesPrice && x.sellerSuppliedCopyToBoard,
   change.isSome && !(x.firstChange matches some (.otherIneligibleUse _)),x.purchasedOnWritingWithoutTax,x.price.base⟩
def filmEquipmentRows (src : String) (x : FilmEquipment) : Plan RegionalEffect :=
  let d := x.price.date
  let event := x.firstChange.map editingChangeDate
  let s := editingStudio x
  let valid := d.valid && event.all (fun v => v.valid && d.stamp ≤ v.stamp) && ExpenseLaw.studioValid s
  let used := Products.atleastHalf s.servicesOrSupportHoursHere s.allHours
  let back := d.valid && x.purchasedOnWritingWithoutTax && (adverseInYear d event).isSome
  let a := retailCriterion
  let k := x.asset
  ⟨src,[generalLayerRelief false (valid && ExpenseLaw.studioQualified s && !back) x.price ++
      seek (!valid) "Check timing, receipts and first-year use.",
    a (used && x.firstYearFilmOrVideoEditingEffectsEtcInCAMinutes > 0),
    a (used && x.firstYearMaintenanceOrTestingSuchGearInCAMinutes > 0),
    regionalRow (Products.atleastHalf s.managementOrMarketingHours s.allHours) "Management use bars relief.",
    regionalRow true "Apply teleproduction definitions.",a used,
    a (Products.atleastHalf s.preceding.1 s.preceding.2 || Products.atleastHalf s.following.1 s.following.2),
    regionalRow true "Film or video editing, transfers, transcoding, dubbing, captions, credits, audio, effects, graphics and animation.",
    a (editingAsset k),a (k matches .machineOrComponent),
    a (editingAsset k && ((k matches .controlsIncludingSoftware) || (k matches .controlReplacement _))),
    regionalRow (k matches .furnitureInventoryOrStorage) "Property excluded.",
    a s.certificateAndRequiredCopy,reservedLocal,reservedRealignment,
    regionalRow s.removedOrConvertedWithinYear "Exempt use lost.",
    deemedSaleAtCost back (event.getD d) x.price.base ++ regionalRow back "Applicable interest also due."]⟩
def soundEditing : FilmEquipment :=
  ⟨farmingRates,(10,100),(50,100),.controlReplacement 12,40,10,49,100,true,true,true,none⟩
theorem production_purpose_and_transfer :
    ExpenseLaw.studioQualified (editingStudio soundEditing) = true ∧
    ExpenseLaw.studioQualified (editingStudio {soundEditing with administrationMarketingManagementMinutes := 50}) = false ∧
    mandatoryAmount powerInvestment.annualAccounts = 68500 ∧
    otherLimit powerInvestment.annualAccounts = 20000 := by decide +kernel
end TaxLaw.StateProcedureLaw
