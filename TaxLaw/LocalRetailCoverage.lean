import TaxLaw.FederalVehicleCases
namespace TaxLaw.RetailTransactionsLaw
open Lean
open LocalCases (LocalRule allBound)

inductive RetailFocus where
  | project | marketAct | certifiedSystems | delegates | toJoin
  | ownLaw | accord | party | twoActivities | ads
  | fees | delivery | carBroker | marketTest | marketRetailer
  | marketDealer | transferred | ownOutlet | sellerAndMarket | oldAllowance
  | marketCommencement | receiptsPresumed | deliveryPresumed | saleCredential | saleDocument
  | useCredential | useDocument | leaseSale | leasePurchase | carAuction
  | misused | changed | stored | mixSale | mixPurchase
  | excise | carried | serviceman | mustApply | misuseNotice
  | mustIssue | reissue | renewal | municipalList | localNumber
  | suspension | refuse | unlicensed | ultimate | inactiveSeller
  | marketPlace | tradeShow | verifiedVendor | foodTruck | feedSale
  | flowers | supportCategories | providerTax | collectAtSource | planSales
  | stateProvider | supportInactive | defaultAssessment | keepRecords | mayExamine
  | supportPrepayment | mustApprove | ceases | quality | dieselSold
  | dieselUsed | qualifiedAgriculture | certifiedDiesel | emissions | definitions
  | motorVehicle | watercraft | aircraft | notified | endOfLease
  | autoSold | boatSold | commercialSeller | privateParty | useDue
  | vehicleFiled | trailerFiled | vesselFiled | dealerFiling | certificateToRegister
  | bodyExclusion | tireRate | highwayRubber | publicService | heavyBase
  | heavySale | roadUse | loadAndPeriod | roadRelief | fuelEconomy
  deriving DecidableEq

def checkedItems : List RetailFocus :=
  [.project,.marketAct,.certifiedSystems,.delegates,.toJoin,
   .ownLaw,.accord,.party,.twoActivities,.ads,
   .fees,.delivery,.carBroker,.marketTest,.marketRetailer,
   .marketDealer,.transferred,.ownOutlet,.sellerAndMarket,.oldAllowance,
   .marketCommencement,.receiptsPresumed,.deliveryPresumed,.saleCredential,.saleDocument,
   .useCredential,.useDocument,.leaseSale,.leasePurchase,.carAuction,
   .misused,.changed,.stored,.mixSale,.mixPurchase,
   .excise,.carried,.serviceman,.mustApply,.misuseNotice,
   .mustIssue,.reissue,.renewal,.municipalList,.localNumber,
   .suspension,.refuse,.unlicensed,.ultimate,.inactiveSeller,
   .marketPlace,.tradeShow,.verifiedVendor,.foodTruck,.feedSale,
   .flowers,.supportCategories,.providerTax,.collectAtSource,.planSales,
   .stateProvider,.supportInactive,.defaultAssessment,.keepRecords,.mayExamine,
   .supportPrepayment,.mustApprove,.ceases,.quality,.dieselSold,
   .dieselUsed,.qualifiedAgriculture,.certifiedDiesel,.emissions,.definitions,
   .motorVehicle,.watercraft,.aircraft,.notified,.endOfLease,
   .autoSold,.boatSold,.commercialSeller,.privateParty,.useDue,
   .vehicleFiled,.trailerFiled,.vesselFiled,.dealerFiling,.certificateToRegister,
   .bodyExclusion,.tireRate,.highwayRubber,.publicService,.heavyBase,
   .heavySale,.roadUse,.loadAndPeriod,.roadRelief,.fuelEconomy]

def sectionPlan : RetailFocus → LocalRule library
  | .project =>
     ⟨"CA:6025@RTC6025.20037021",.project,_,_,Question.caption,Reply.caption,
       branchesCaption false,fun x => congrArg (Option.map Reply.caption) (decideCaption false x)⟩
  | .marketAct =>
     ⟨"CA:6040@RTC6040.201952",.marketAct,_,_,Question.caption,Reply.caption,
       branchesCaption true,fun x => congrArg (Option.map Reply.caption) (decideCaption true x)⟩
  | .certifiedSystems =>
     ⟨"CA:6026@RTC6026.20037021",.certifiedSystems,_,_,Question.certification,Reply.certification,
       branchesCertification,fun x => congrArg (Option.map Reply.certification) (decideCertification x)⟩
  | .delegates =>
     ⟨"CA:6027@RTC6027.20037021",.delegates,_,_,Question.delegation,Reply.delegation,
       branchesDelegation,fun x => congrArg (Option.map Reply.delegation) (decideDelegation x)⟩
  | .toJoin =>
     ⟨"CA:6029@RTC6029.20037021",.toJoin,_,_,Question.toSign,Reply.toSign,
       branchesToSign,fun x => congrArg (Option.map Reply.toSign) (decideToSign x)⟩
  | .ownLaw =>
     ⟨"CA:6028@RTC6028.20037021",.ownLaw,_,_,Question.force,Reply.force,
       branchesForce,fun x => congrArg (Option.map Reply.force) (decideForce x)⟩
  | .accord =>
     ⟨"CA:6030@RTC6030.20037021",.accord,_,_,Question.force,Reply.force,
       branchesForce,fun x => congrArg (Option.map Reply.force) (decideForce x)⟩
  | .party =>
     ⟨"CA:6031@RTC6031.20037021",.party,_,_,Question.force,Reply.force,
       branchesForce,fun x => congrArg (Option.map Reply.force) (decideForce x)⟩
  | .twoActivities =>
     ⟨"CA:6041@RTC6041.20214211",.twoActivities,_,_,Question.covered,Reply.covered,
       branchesCovered,fun x => congrArg (Option.map Reply.covered) (decideCovered x)⟩
  | .ads =>
     ⟨"CA:6041.1@RTC6041.1.2019342",.ads,_,_,Question.advertise,Reply.advertise,
       branchesAdvertise,fun x => congrArg (Option.map Reply.advertise) (decideAdvertise x)⟩
  | .fees =>
     ⟨"CA:6041.2@RTC6041.2.2025171",.fees,_,_,Question.feeScope,Reply.feeScope,
       branchesFeeScope,fun x => congrArg (Option.map Reply.feeScope) (decideFeeScope x)⟩
  | .delivery =>
     ⟨"CA:6041.5@RTC6041.5.2019344",.delivery,_,_,Question.courier,Reply.courier,
       branchesCourier,fun x => congrArg (Option.map Reply.courier) (decideCourier x)⟩
  | .carBroker =>
     ⟨"CA:6041.6@RTC6041.6.20222281",.carBroker,_,_,Question.rental,Reply.rental,
       branchesRental,fun x => congrArg (Option.map Reply.rental) (decideRental x)⟩
  | .marketTest =>
     ⟨"CA:6042@RTC6042.20214213",.marketTest,_,_,Question.counted,Reply.counted,
       branchesCounted,fun x => congrArg (Option.map Reply.counted) (decideCounted x)⟩
  | .marketRetailer =>
     ⟨"CA:6043@RTC6043.201952",.marketRetailer,_,_,Question.collect,Reply.collect,
       branchesCollect false,fun x => congrArg (Option.map Reply.collect) (decideCollect false x)⟩
  | .marketDealer =>
     ⟨"CA:6043.1@RTC6043.1.20214214",.marketDealer,_,_,Question.collect,Reply.collect,
       branchesCollect true,fun x => congrArg (Option.map Reply.collect) (decideCollect true x)⟩
  | .transferred =>
     ⟨"CA:6046@RTC6046.20214216",.transferred,_,_,Question.collect,Reply.collect,
       branchesCollect false,fun x => congrArg (Option.map Reply.collect) (decideCollect false x)⟩
  | .ownOutlet =>
     ⟨"CA:6045@RTC6045.20214215",.ownOutlet,_,_,Question.independent,Reply.independent,
       branchesIndependent,fun x => congrArg (Option.map Reply.independent) (decideIndependent x)⟩
  | .sellerAndMarket =>
     ⟨"CA:6044@RTC6044.201952",.sellerAndMarket,_,_,Question.volume,Reply.volume,
       branchesVolume,fun x => congrArg (Option.map Reply.volume) (decideVolume x)⟩
  | .oldAllowance =>
     ⟨"CA:6047@RTC6047.20214217",.oldAllowance,_,_,Question.relief,Reply.relief,
       branchesRelief,fun x => congrArg (Option.map Reply.relief) (decideRelief x)⟩
  | .marketCommencement =>
     ⟨"CA:6049.5@RTC6049.5.201952",.marketCommencement,_,_,Question.inForce,Reply.inForce,
       branchesInForce,fun x => congrArg (Option.map Reply.inForce) (decideInForce x)⟩
  | .receiptsPresumed =>
     ⟨"CA:6091@RTC6091.194136",.receiptsPresumed,_,_,Question.resaleBurden,Reply.resaleBurden,
       branchesResaleBurden false,fun x => congrArg (Option.map Reply.resaleBurden) (decideResaleBurden false x)⟩
  | .deliveryPresumed =>
     ⟨"CA:6241@RTC6241.194136",.deliveryPresumed,_,_,Question.resaleBurden,Reply.resaleBurden,
       branchesResaleBurden true,fun x => congrArg (Option.map Reply.resaleBurden) (decideResaleBurden true x)⟩
  | .saleCredential =>
     ⟨"CA:6092@RTC6092.19662",.saleCredential,_,_,Question.document,Reply.document,
       branchesDocument,fun x => congrArg (Option.map Reply.document) (decideDocument x)⟩
  | .saleDocument =>
     ⟨"CA:6093@RTC6093.194136",.saleDocument,_,_,Question.document,Reply.document,
       branchesDocument,fun x => congrArg (Option.map Reply.document) (decideDocument x)⟩
  | .useCredential =>
     ⟨"CA:6242@RTC6242.19662",.useCredential,_,_,Question.document,Reply.document,
       branchesDocument,fun x => congrArg (Option.map Reply.document) (decideDocument x)⟩
  | .useDocument =>
     ⟨"CA:6243@RTC6243.194136",.useDocument,_,_,Question.document,Reply.document,
       branchesDocument,fun x => congrArg (Option.map Reply.document) (decideDocument x)⟩
  | .leaseSale =>
     ⟨"CA:6092.1@RTC6092.1.19791161",.leaseSale,_,_,Question.lessor,Reply.lessor,
       branchesLessor,fun x => congrArg (Option.map Reply.lessor) (decideLessor x)⟩
  | .leasePurchase =>
     ⟨"CA:6243.1@RTC6243.1.19791161",.leasePurchase,_,_,Question.lessor,Reply.lessor,
       branchesLessor,fun x => congrArg (Option.map Reply.lessor) (decideLessor x)⟩
  | .carAuction =>
     ⟨"CA:6092.5@RTC6092.5.20127561",.carAuction,_,_,Question.auction,Reply.auction,
       branchesAuction,fun x => congrArg (Option.map Reply.auction) (decideAuction x)⟩
  | .misused =>
     ⟨"CA:6094.5@RTC6094.5.198414905",.misused,_,_,Question.falseResale,Reply.falseResale,
       branchesFalseResale,fun x => congrArg (Option.map Reply.falseResale) (decideFalseResale x)⟩
  | .changed =>
     ⟨"CA:6094@RTC6094.198013521",.changed,_,_,Question.firstUse,Reply.firstUse,
       branchesFirstUse false,fun x => congrArg (Option.map Reply.firstUse) (decideFirstUse false x)⟩
  | .stored =>
     ⟨"CA:6244@RTC6244.198013522",.stored,_,_,Question.firstUse,Reply.firstUse,
       branchesFirstUse true,fun x => congrArg (Option.map Reply.firstUse) (decideFirstUse true x)⟩
  | .mixSale =>
     ⟨"CA:6095@RTC6095.19833372",.mixSale,_,_,Question.stock,Reply.stock,
       branchesStock,fun x => congrArg (Option.map Reply.stock) (decideStock x)⟩
  | .mixPurchase =>
     ⟨"CA:6245@RTC6245.19833373",.mixPurchase,_,_,Question.stock,Reply.stock,
       branchesStock,fun x => congrArg (Option.map Reply.stock) (decideStock x)⟩
  | .excise =>
     ⟨"CA:6245.5@RTC6245.5.20009231.6",.excise,_,_,Question.fuelExcise,Reply.fuelExcise,
       branchesFuelExcise,fun x => congrArg (Option.map Reply.fuelExcise) (decideFuelExcise x)⟩
  | .carried =>
     ⟨"CA:6246@RTC6246.1943699",.carried,_,_,Question.brought,Reply.brought,
       branchesBrought,fun x => congrArg (Option.map Reply.brought) (decideBrought x)⟩
  | .serviceman =>
     ⟨"CA:6249@RTC6249.19631858",.serviceman,_,_,Question.orders,Reply.orders,
       branchesOrders,fun x => congrArg (Option.map Reply.orders) (decideOrders x)⟩
  | .mustApply =>
     ⟨"CA:6066@RTC6066.20009231.4",.mustApply,_,_,Question.permitPlaces,Reply.permitPlaces,
       branchesPermitPlaces,fun x => congrArg (Option.map Reply.permitPlaces) (decidePermitPlaces x)⟩
  | .misuseNotice =>
     ⟨"CA:6066.5@RTC6066.5.1980912",.misuseNotice,_,_,Question.permitPlaces,Reply.permitPlaces,
       branchesPermitPlaces,fun x => congrArg (Option.map Reply.permitPlaces) (decidePermitPlaces x)⟩
  | .mustIssue =>
     ⟨"CA:6067@RTC6067.2006538614",.mustIssue,_,_,Question.permitPlaces,Reply.permitPlaces,
       branchesPermitPlaces,fun x => congrArg (Option.map Reply.permitPlaces) (decidePermitPlaces x)⟩
  | .reissue =>
     ⟨"CA:6068@RTC6068.19665",.reissue,_,_,Question.permitPlaces,Reply.permitPlaces,
       branchesPermitPlaces,fun x => congrArg (Option.map Reply.permitPlaces) (decidePermitPlaces x)⟩
  | .renewal =>
     ⟨"CA:6069@RTC6069.20095451",.renewal,_,_,Question.permitPlaces,Reply.permitPlaces,
       branchesPermitPlaces,fun x => congrArg (Option.map Reply.permitPlaces) (decidePermitPlaces x)⟩
  | .municipalList =>
     ⟨"CA:6066.3@RTC6066.3.200347121",.municipalList,_,_,Question.localApplication,Reply.localApplication,
       branchesLocalApplication,fun x => congrArg (Option.map Reply.localApplication) (decideLocalApplication x)⟩
  | .localNumber =>
     ⟨"CA:6066.4@RTC6066.4.200347121.1",.localNumber,_,_,Question.localApplication,Reply.localApplication,
       branchesLocalApplication,fun x => congrArg (Option.map Reply.localApplication) (decideLocalApplication x)⟩
  | .suspension =>
     ⟨"CA:6070@RTC6070.19665",.suspension,_,_,Question.cancelPermit,Reply.cancelPermit,
       branchesCancelPermit,fun x => congrArg (Option.map Reply.cancelPermit) (decideCancelPermit x)⟩
  | .refuse =>
     ⟨"CA:6070.5@RTC6070.5.20117342",.refuse,_,_,Question.refusal,Reply.refusal,
       branchesPermitDenial,fun x => congrArg (Option.map Reply.refusal) (decidePermitDenial x)⟩
  | .unlicensed =>
     ⟨"CA:6071@RTC6071.198613618",.unlicensed,_,_,Question.withoutLicense,Reply.withoutLicense,
       branchesWithoutLicense,fun x => congrArg (Option.map Reply.withoutLicense) (decideWithoutLicense x)⟩
  | .ultimate =>
     ⟨"CA:6071.1@RTC6071.1.199311091",.ultimate,_,_,Question.permitTransfer,Reply.permitTransfer,
       branchesPermitTransfer,fun x => congrArg (Option.map Reply.permitTransfer) (decidePermitTransfer x)⟩
  | .inactiveSeller =>
     ⟨"CA:6072@RTC6072.198410201",.inactiveSeller,_,_,Question.inactive,Reply.inactive,
       branchesInactive,fun x => congrArg (Option.map Reply.inactive) (decideInactive x)⟩
  | .marketPlace =>
     ⟨"CA:6073@RTC6073.19949032",.marketPlace,_,_,Question.venue,Reply.venue,
       branchesVenue,fun x => congrArg (Option.map Reply.venue) (decideVenue x)⟩
  | .tradeShow =>
     ⟨"CA:6073.2@RTC6073.2.19943931",.tradeShow,_,_,Question.venue,Reply.venue,
       branchesVenue,fun x => congrArg (Option.map Reply.venue) (decideVenue x)⟩
  | .verifiedVendor =>
     ⟨"CA:6073.1@RTC6073.1.198811388",.verifiedVendor,_,_,Question.forms,Reply.forms,
       branchesForms,fun x => congrArg (Option.map Reply.forms) (decideForms x)⟩
  | .foodTruck =>
     ⟨"CA:6074@RTC6074.19961023413",.foodTruck,_,_,Question.catering,Reply.catering,
       branchesCatering,fun x => congrArg (Option.map Reply.catering) (decideCatering x)⟩
  | .feedSale =>
     ⟨"CA:6075@RTC6075.19956961",.feedSale,_,_,Question.hay,Reply.hay,
       branchesHay,fun x => congrArg (Option.map Reply.hay) (decideHay x)⟩
  | .flowers =>
     ⟨"CA:6077@RTC6077.2004183322",.flowers,_,_,Question.florist,Reply.florist,
       branchesFlorist,fun x => congrArg (Option.map Reply.florist) (decideFlorist x)⟩
  | .supportCategories =>
     ⟨"CA:6150@RTC6150.20107257",.supportCategories,_,_,Question.provider,Reply.provider,
       branchesProvider,fun x => congrArg (Option.map Reply.provider) (decideProvider x)⟩
  | .providerTax =>
     ⟨"CA:6151@RTC6151.2012475",.providerTax,_,_,Question.provider,Reply.provider,
       branchesProvider,fun x => congrArg (Option.map Reply.provider) (decideProvider x)⟩
  | .collectAtSource =>
     ⟨"CA:6152@RTC6152.20107257",.collectAtSource,_,_,Question.homeCare,Reply.homeCare,
       branchesHomeCare,fun x => congrArg (Option.map Reply.homeCare) (decideHomeCare x)⟩
  | .planSales =>
     ⟨"CA:6156@RTC6156.20107257",.planSales,_,_,Question.homeCare,Reply.homeCare,
       branchesHomeCare,fun x => congrArg (Option.map Reply.homeCare) (decideHomeCare x)⟩
  | .stateProvider =>
     ⟨"CA:6158@RTC6158.20107257",.stateProvider,_,_,Question.homeCare,Reply.homeCare,
       branchesHomeCare,fun x => congrArg (Option.map Reply.homeCare) (decideHomeCare x)⟩
  | .supportInactive =>
     ⟨"CA:6160@RTC6160.20107257",.supportInactive,_,_,Question.homeCare,Reply.homeCare,
       branchesHomeCare,fun x => congrArg (Option.map Reply.homeCare) (decideHomeCare x)⟩
  | .defaultAssessment =>
     ⟨"CA:6162@RTC6162.20107257",.defaultAssessment,_,_,Question.homeCare,Reply.homeCare,
       branchesHomeCare,fun x => congrArg (Option.map Reply.homeCare) (decideHomeCare x)⟩
  | .keepRecords =>
     ⟨"CA:6164@RTC6164.20107257",.keepRecords,_,_,Question.homeCare,Reply.homeCare,
       branchesHomeCare,fun x => congrArg (Option.map Reply.homeCare) (decideHomeCare x)⟩
  | .mayExamine =>
     ⟨"CA:6166@RTC6166.20107257",.mayExamine,_,_,Question.homeCare,Reply.homeCare,
       branchesHomeCare,fun x => congrArg (Option.map Reply.homeCare) (decideHomeCare x)⟩
  | .supportPrepayment =>
     ⟨"CA:6154@RTC6154.20107257",.supportPrepayment,_,_,Question.approvalDates,Reply.approvalDates,
       branchesApprovalDates,fun x => congrArg (Option.map Reply.approvalDates) (decideApprovalDates x)⟩
  | .mustApprove =>
     ⟨"CA:6170@RTC6170.20107257",.mustApprove,_,_,Question.approvalDates,Reply.approvalDates,
       branchesApprovalDates,fun x => congrArg (Option.map Reply.approvalDates) (decideApprovalDates x)⟩
  | .ceases =>
     ⟨"CA:6172@RTC6172.20107257",.ceases,_,_,Question.approvalDates,Reply.approvalDates,
       branchesApprovalDates,fun x => congrArg (Option.map Reply.approvalDates) (decideApprovalDates x)⟩
  | .quality =>
     ⟨"CA:6168@RTC6168.20107257",.quality,_,_,Question.qualityFund,Reply.qualityFund,
       branchesQualityFund,fun x => congrArg (Option.map Reply.qualityFund) (decideQualityFund x)⟩
  | .dieselSold =>
     ⟨"CA:6051.8@RTC6051.8.2017523",.dieselSold,_,_,Question.dieselRate,Reply.dieselRate,
       branchesDieselRate true,fun x => congrArg (Option.map Reply.dieselRate) (decideDieselRate true x)⟩
  | .dieselUsed =>
     ⟨"CA:6201.8@RTC6201.8.2017524",.dieselUsed,_,_,Question.dieselRate,Reply.dieselRate,
       branchesDieselRate false,fun x => congrArg (Option.map Reply.dieselRate) (decideDieselRate false x)⟩
  | .qualifiedAgriculture =>
     ⟨"CA:6357.1@RTC6357.1.20011566",.qualifiedAgriculture,_,_,Question.farmFuel,Reply.farmFuel,
       branchesFarmFuel,fun x => congrArg (Option.map Reply.farmFuel) (decideFarmFuel x)⟩
  | .certifiedDiesel =>
     ⟨"CA:6357.3@RTC6357.3.2011617",.certifiedDiesel,_,_,Question.dieselCertificate,Reply.dieselCertificate,
       branchesDieselCertificate,fun x => congrArg (Option.map Reply.dieselCertificate) (decideDieselCertificate x)⟩
  | .emissions =>
     ⟨"CA:6263@RTC6263.2000324",.emissions,_,_,Question.labelDuty,Reply.labelDuty,
       branchesLabelDuty,fun x => congrArg (Option.map Reply.labelDuty) (decideLabelDuty x)⟩
  | .definitions =>
     ⟨"CA:6271@RTC6271.19652",.definitions,_,_,Question.construction,Reply.construction,
       branchesConstruction,fun x => congrArg (Option.map Reply.construction) (decideConstruction x)⟩
  | .motorVehicle =>
     ⟨"CA:6272@RTC6272.19711816",.motorVehicle,_,_,Question.motor,Reply.motor,
       branchesMotor,fun x => congrArg (Option.map Reply.motor) (decideMotor x)⟩
  | .watercraft =>
     ⟨"CA:6273@RTC6273.19711634",.watercraft,_,_,Question.boat,Reply.boat,
       branchesBoat,fun x => congrArg (Option.map Reply.boat) (decideBoat x)⟩
  | .aircraft =>
     ⟨"CA:6274@RTC6274.198215899",.aircraft,_,_,Question.plane,Reply.plane,
       branchesPlane,fun x => congrArg (Option.map Reply.plane) (decidePlane x)⟩
  | .notified =>
     ⟨"CA:6275@RTC6275.20008616",.notified,_,_,Question.noticingDealer,Reply.noticingDealer,
       branchesNoticingDealer,fun x => congrArg (Option.map Reply.noticingDealer) (decideNoticingDealer x)⟩
  | .endOfLease =>
     ⟨"CA:6277@RTC6277.19761284",.endOfLease,_,_,Question.leaseBuyout,Reply.leaseBuyout,
       branchesLeaseBuyout,fun x => congrArg (Option.map Reply.leaseBuyout) (decideLeaseBuyout x)⟩
  | .autoSold =>
     ⟨"CA:6282@RTC6282.198312861",.autoSold,_,_,Question.saleOnly,Reply.saleOnly,
       branchesSaleOnly true,fun x => congrArg (Option.map Reply.saleOnly) (decideSaleOnly true x)⟩
  | .boatSold =>
     ⟨"CA:6283@RTC6283.19955558",.boatSold,_,_,Question.saleOnly,Reply.saleOnly,
       branchesSaleOnly false,fun x => congrArg (Option.map Reply.saleOnly) (decideSaleOnly false x)⟩
  | .commercialSeller =>
     ⟨"CA:6284@RTC6284.1982158911",.commercialSeller,_,_,Question.retainPermit,Reply.retainPermit,
       branchesRetainPermit,fun x => congrArg (Option.map Reply.retainPermit) (decideRetainPermit x)⟩
  | .privateParty =>
     ⟨"CA:6285@RTC6285.20008616.1",.privateParty,_,_,Question.related,Reply.related,
       branchesRelated,fun x => congrArg (Option.map Reply.related) (decideRelated x)⟩
  | .useDue =>
     ⟨"CA:6291@RTC6291.20008616.2",.useDue,_,_,Question.dueNow,Reply.dueNow,
       branchesDueNow,fun x => congrArg (Option.map Reply.dueNow) (decideDueNow x)⟩
  | .vehicleFiled =>
     ⟨"CA:6292@RTC6292.19912362",.vehicleFiled,_,_,Question.route,Reply.route,
       branchesRoute .registered,fun x => congrArg (Option.map Reply.route) (decideRoute .registered x)⟩
  | .trailerFiled =>
     ⟨"CA:6293@RTC6293.20008616.3",.trailerFiled,_,_,Question.route,Reply.route,
       branchesRoute .identified,fun x => congrArg (Option.map Reply.route) (decideRoute .identified x)⟩
  | .vesselFiled =>
     ⟨"CA:6294@RTC6294.19826651",.vesselFiled,_,_,Question.route,Reply.route,
       branchesRoute .undocumented,fun x => congrArg (Option.map Reply.route) (decideRoute .undocumented x)⟩
  | .dealerFiling =>
     ⟨"CA:6295@RTC6295.2025172",.dealerFiling,_,_,Question.dealerPay,Reply.dealerPay,
       branchesDealerPay,fun x => congrArg (Option.map Reply.dealerPay) (decideDealerPay x)⟩
  | .certificateToRegister =>
     ⟨"CA:6422.1@RTC6422.1.1984144190",.certificateToRegister,_,_,Question.clearance,Reply.clearance,
       branchesClearance,fun x => congrArg (Option.map Reply.clearance) (decideClearance x)⟩
  | .bodyExclusion =>
     ⟨"US:4053",.bodyExclusion,_,_,Question.design,Reply.design,
       branchesDesign,fun x => congrArg (Option.map Reply.design) (decideDesign x)⟩
  | .tireRate =>
     ⟨"US:4071",.tireRate,_,_,Question.tireExcise,Reply.tireExcise,
       branchesTireExcise,fun x => congrArg (Option.map Reply.tireExcise) (decideTireExcise x)⟩
  | .highwayRubber =>
     ⟨"US:4072",.highwayRubber,_,_,Question.tireSpecs,Reply.tireSpecs,
       branchesTireSpecs,fun x => congrArg (Option.map Reply.tireSpecs) (decideTireSpecs x)⟩
  | .publicService =>
     ⟨"US:4073",.publicService,_,_,Question.serviceSale,Reply.serviceSale,
       branchesServiceSale,fun x => congrArg (Option.map Reply.serviceSale) (decideServiceSale x)⟩
  | .heavyBase =>
     ⟨"US:4052",.heavyBase,_,_,Question.firstParty,Reply.firstParty,
       branchesFirstParty,fun x => congrArg (Option.map Reply.firstParty) (decideFirstParty x)⟩
  | .heavySale =>
     ⟨"US:4051",.heavySale,_,_,Question.firstTruck,Reply.firstTruck,
       branchesFirstTruck,fun x => congrArg (Option.map Reply.firstTruck) (decideFirstTruck x)⟩
  | .roadUse =>
     ⟨"US:4481",.roadUse,_,_,Question.highway,Reply.highway,
       branchesHighway,fun x => congrArg (Option.map Reply.highway) (decideHighway x)⟩
  | .loadAndPeriod =>
     ⟨"US:4482",.loadAndPeriod,_,_,Question.weight,Reply.weight,
       branchesWeight,fun x => congrArg (Option.map Reply.weight) (decideWeight x)⟩
  | .roadRelief =>
     ⟨"US:4483",.roadRelief,_,_,Question.specialUse,Reply.specialUse,
       branchesSpecialUse,fun x => congrArg (Option.map Reply.specialUse) (decideSpecialUse x)⟩
  | .fuelEconomy =>
     ⟨"US:4064",.fuelEconomy,_,_,Question.guzzler,Reply.guzzler,
       branchesGuzzler,fun x => congrArg (Option.map Reply.guzzler) (decideGuzzler x)⟩

variable (sources : RetailFocus → Paragraphs.Page)
def sourceKeys := LocalCases.keys sources checkedItems
def localCertificates (src : allBound sectionPlan sources) :=
     checkedItems.map (LocalCases.certify sectionPlan sources src)
theorem local_sections_complete (src : allBound sectionPlan sources) :
     Whole.complete (sourceKeys sources) (localCertificates sources src) 2025 :=
    LocalCases.table_complete _ _ _ src (by intro h; cases h)
end TaxLaw.RetailTransactionsLaw
