import TaxLaw.StateProcedureAdvertisedAuctionRules
namespace TaxLaw.StateProcedureAdvertisedAuctionLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def advertisedAuctionCode : AdvertisedAuctionQuestion → Code
  | .ca11512 .. => .ca11512
  | .ca30356 .. => .ca30356
  | .ca32372 .. => .ca32372
  | .ca38552 .. => .ca38552
  | .ca43432 .. => .ca43432
  | .ca45552 .. => .ca45552
  | .ca46442 .. => .ca46442
  | .ca50129 .. => .ca50129
  | .ca55182 .. => .ca55182
  | .ca60462 .. => .ca60462
  | .ca60462x6 .. => .ca60462x6
  | .ca7892 .. => .ca7892
  | .ca9012 .. => .ca9012
  | .ca9012x6 .. => .ca9012x6
  | .ca6797 .. => .ca6797
  | .ca19262 .. => .ca19262

theorem advertisedAuction_every_paragraph (x : AdvertisedAuctionQuestion) :
    coveredRows (advertisedAuctionPlan x) (advertisedAuctionCode x).words ∧
    consequence ⟨advertisedAuctionCode x,some true,.advertisedAuction x⟩ = .effect (.advertisedAuction (decidePlan (advertisedAuctionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assetsAfterTaxSaleCode : AssetsAfterTaxSaleQuestion → Code
  | .ca11513 .. => .ca11513
  | .ca11514 .. => .ca11514
  | .ca30357 .. => .ca30357
  | .ca30358 .. => .ca30358
  | .ca32373 .. => .ca32373
  | .ca32374 .. => .ca32374
  | .ca38553 .. => .ca38553
  | .ca38554 .. => .ca38554
  | .ca43433 .. => .ca43433
  | .ca43434 .. => .ca43434
  | .ca45553 .. => .ca45553
  | .ca45554 .. => .ca45554
  | .ca46443 .. => .ca46443
  | .ca46444 .. => .ca46444
  | .ca50130 .. => .ca50130
  | .ca50131 .. => .ca50131
  | .ca55183 .. => .ca55183
  | .ca55184 .. => .ca55184
  | .ca60463 .. => .ca60463
  | .ca60464 .. => .ca60464
  | .ca7894 .. => .ca7894
  | .ca7893 .. => .ca7893
  | .ca7895 .. => .ca7895
  | .ca9013 .. => .ca9013
  | .ca9014 .. => .ca9014
  | .ca6798 .. => .ca6798
  | .ca6799 .. => .ca6799
  | .ca19263 .. => .ca19263

theorem assetsAfterTaxSale_every_paragraph (x : AssetsAfterTaxSaleQuestion) :
    coveredRows (assetsAfterTaxSalePlan x) (assetsAfterTaxSaleCode x).words ∧
    consequence ⟨assetsAfterTaxSaleCode x,some true,.assetsAfterTaxSale x⟩ = .effect (.assetsAfterTaxSale (decidePlan (assetsAfterTaxSalePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def reauctionOfStatePropertyCode : ReauctionOfStatePropertyQuestion → Code
  | .ca7931 .. => .ca7931
  | .ca7932 .. => .ca7932
  | .ca7933 .. => .ca7933
  | .ca7934 .. => .ca7934
  | .ca7935 .. => .ca7935

theorem reauctionOfStateProperty_every_paragraph (x : ReauctionOfStatePropertyQuestion) :
    coveredRows (reauctionOfStatePropertyPlan x) (reauctionOfStatePropertyCode x).words ∧
    consequence ⟨reauctionOfStatePropertyCode x,some true,.reauctionOfStateProperty x⟩ = .effect (.reauctionOfStateProperty (decidePlan (reauctionOfStatePropertyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def protectedReliefPaymentCode : ProtectedReliefPaymentQuestion → Code
  | .ca19265x5 .. => .ca19265x5

theorem protectedReliefPayment_every_paragraph (x : ProtectedReliefPaymentQuestion) :
    coveredRows (protectedReliefPaymentPlan x) (protectedReliefPaymentCode x).words ∧
    consequence ⟨protectedReliefPaymentCode x,some true,.protectedReliefPayment x⟩ = .effect (.protectedReliefPayment (decidePlan (protectedReliefPaymentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def deliveryOfDeterminationsCode : DeliveryOfDeterminationsQuestion → Code
  | .ca30206 .. => .ca30206
  | .ca38416 .. => .ca38416
  | .ca40076 .. => .ca40076
  | .ca41075 .. => .ca41075
  | .ca46202 .. => .ca46202
  | .ca60311 .. => .ca60311
  | .ca7671 .. => .ca7671
  | .ca8781 .. => .ca8781
  | .ca6486 .. => .ca6486

theorem deliveryOfDeterminations_every_paragraph (x : DeliveryOfDeterminationsQuestion) :
    coveredRows (deliveryOfDeterminationsPlan x) (deliveryOfDeterminationsCode x).words ∧
    consequence ⟨deliveryOfDeterminationsCode x,some true,.deliveryOfDeterminations x⟩ = .effect (.deliveryOfDeterminations (decidePlan (deliveryOfDeterminationsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def crossReferenceNoticeCode : CrossReferenceNoticeQuestion → Code
  | .ca30365 .. => .ca30365
  | .ca32404 .. => .ca32404
  | .ca38605 .. => .ca38605
  | .ca40115 .. => .ca40115
  | .ca41104 .. => .ca41104
  | .ca43454 .. => .ca43454
  | .ca45654 .. => .ca45654
  | .ca46505 .. => .ca46505
  | .ca50142 .. => .ca50142
  | .ca55224 .. => .ca55224
  | .ca6906 .. => .ca6906
  | .ca32306 .. => .ca32306
  | .ca43307 .. => .ca43307
  | .ca45307 .. => .ca45307
  | .ca46357 .. => .ca46357
  | .ca50120 .. => .ca50120
  | .ca55087 .. => .ca55087
  | .ca7707 .. => .ca7707
  | .ca6515 .. => .ca6515
  | .ca6539 .. => .ca6539
  | .ca6566 .. => .ca6566

theorem crossReferenceNotice_every_paragraph (x : CrossReferenceNoticeQuestion) :
    coveredRows (crossReferenceNoticePlan x) (crossReferenceNoticeCode x).words ∧
    consequence ⟨crossReferenceNoticeCode x,some true,.crossReferenceNotice x⟩ = .effect (.crossReferenceNotice (decidePlan (crossReferenceNoticePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assessmentAndExtensionCode : AssessmentAndExtensionQuestion → Code
  | .ca30207 .. => .ca30207
  | .ca32272 .. => .ca32272
  | .ca38417 .. => .ca38417
  | .ca40077 .. => .ca40077
  | .ca41076 .. => .ca41076
  | .ca43202 .. => .ca43202
  | .ca45202 .. => .ca45202
  | .ca46203 .. => .ca46203
  | .ca50113x1 .. => .ca50113x1
  | .ca55062 .. => .ca55062
  | .ca60315 .. => .ca60315
  | .ca7675 .. => .ca7675
  | .ca8782 .. => .ca8782
  | .ca6487 .. => .ca6487
  | .ca30208 .. => .ca30208
  | .ca32273 .. => .ca32273
  | .ca38419 .. => .ca38419
  | .ca40079 .. => .ca40079
  | .ca41078 .. => .ca41078
  | .ca43204 .. => .ca43204
  | .ca45203 .. => .ca45203
  | .ca46205 .. => .ca46205
  | .ca50113x2 .. => .ca50113x2
  | .ca55064 .. => .ca55064
  | .ca60317 .. => .ca60317
  | .ca7676 .. => .ca7676
  | .ca8783 .. => .ca8783
  | .ca6488 .. => .ca6488

theorem assessmentAndExtension_every_paragraph (x : AssessmentAndExtensionQuestion) :
    coveredRows (assessmentAndExtensionPlan x) (assessmentAndExtensionCode x).words ∧
    consequence ⟨assessmentAndExtensionCode x,some true,.assessmentAndExtension x⟩ = .effect (.assessmentAndExtension (decidePlan (assessmentAndExtensionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca11512 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca11512 truckAnnouncement)
  | .ca30356 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca30356 truckAnnouncement)
  | .ca32372 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca32372 truckAnnouncement)
  | .ca38552 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca38552 truckAnnouncement)
  | .ca43432 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca43432 truckAnnouncement)
  | .ca45552 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca45552 truckAnnouncement)
  | .ca46442 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca46442 truckAnnouncement)
  | .ca50129 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca50129 {truckAnnouncement with statedCents := 1070})
  | .ca55182 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca55182 truckAnnouncement)
  | .ca60462 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca60462 truckAnnouncement)
  | .ca60462x6 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca60462x6 {truckAnnouncement with taking := {privateTruck with kind := .qualifiedMotorVehicle}})
  | .ca7892 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca7892 {truckAnnouncement with taking := {singleTruck with bureau := .controller}})
  | .ca9012 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca9012 truckAnnouncement)
  | .ca9012x6 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca9012x6 {truckAnnouncement with taking := privateTruck})
  | .ca6797 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca6797 truckAnnouncement)
  | .ca19262 => interpretationOf library advertisedAuctionCode advertisedAuctionPlan
      .advertisedAuction .advertisedAuction advertisedAuction_every_paragraph (.ca19262 ftbAnnouncement)
  | .ca11513 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca11513 saleOfTruck)
  | .ca11514 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca11514 saleOfTruck)
  | .ca30357 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca30357 saleOfTruck)
  | .ca30358 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca30358 saleOfTruck)
  | .ca32373 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca32373 saleOfTruck)
  | .ca32374 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca32374 saleOfTruck)
  | .ca38553 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca38553 saleOfTruck)
  | .ca38554 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca38554 saleOfTruck)
  | .ca43433 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca43433 saleOfTruck)
  | .ca43434 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca43434 saleOfTruck)
  | .ca45553 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca45553 saleOfTruck)
  | .ca45554 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca45554 saleOfTruck)
  | .ca46443 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca46443 saleOfTruck)
  | .ca46444 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca46444 saleOfTruck)
  | .ca50130 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca50130 {saleOfTruck with announcement := {truckAnnouncement with statedCents := 1070}})
  | .ca50131 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca50131 {saleOfTruck with announcement := {truckAnnouncement with statedCents := 1070}})
  | .ca55183 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca55183 saleOfTruck)
  | .ca55184 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca55184 saleOfTruck)
  | .ca60463 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca60463 saleOfTruck)
  | .ca60464 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca60464 saleOfTruck)
  | .ca7894 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca7894 {saleOfTruck with seller := .controller, announcement := {truckAnnouncement with taking := {singleTruck with bureau := .controller}}})
  | .ca7893 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca7893 {saleOfTruck with seller := .controller, announcement := {truckAnnouncement with taking := {singleTruck with bureau := .controller}}})
  | .ca7895 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca7895 {saleOfTruck with seller := .controller, announcement := {truckAnnouncement with taking := {singleTruck with bureau := .controller}}})
  | .ca9013 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca9013 saleOfTruck)
  | .ca9014 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca9014 saleOfTruck)
  | .ca6798 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca6798 saleOfTruck)
  | .ca6799 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca6799 saleOfTruck)
  | .ca19263 => interpretationOf library assetsAfterTaxSaleCode assetsAfterTaxSalePlan
      .assetsAfterTaxSale .assetsAfterTaxSale assetsAfterTaxSale_every_paragraph (.ca19263 {saleOfTruck with announcement := ftbAnnouncement, seller := .franchiseBoard})
  | .ca7931 => interpretationOf library reauctionOfStatePropertyCode reauctionOfStatePropertyPlan
      .reauctionOfStateProperty .reauctionOfStateProperty reauctionOfStateProperty_every_paragraph (.ca7931 reauctionExample)
  | .ca7932 => interpretationOf library reauctionOfStatePropertyCode reauctionOfStatePropertyPlan
      .reauctionOfStateProperty .reauctionOfStateProperty reauctionOfStateProperty_every_paragraph (.ca7932 reauctionExample)
  | .ca7933 => interpretationOf library reauctionOfStatePropertyCode reauctionOfStatePropertyPlan
      .reauctionOfStateProperty .reauctionOfStateProperty reauctionOfStateProperty_every_paragraph (.ca7933 reauctionExample)
  | .ca7934 => interpretationOf library reauctionOfStatePropertyCode reauctionOfStatePropertyPlan
      .reauctionOfStateProperty .reauctionOfStateProperty reauctionOfStateProperty_every_paragraph (.ca7934 reauctionExample)
  | .ca7935 => interpretationOf library reauctionOfStatePropertyCode reauctionOfStatePropertyPlan
      .reauctionOfStateProperty .reauctionOfStateProperty reauctionOfStateProperty_every_paragraph (.ca7935 reauctionExample)
  | .ca19265x5 => interpretationOf library protectedReliefPaymentCode protectedReliefPaymentPlan
      .protectedReliefPayment .protectedReliefPayment protectedReliefPayment_every_paragraph (.ca19265x5 reliefAccount)
  | .ca30206 => interpretationOf library deliveryOfDeterminationsCode deliveryOfDeterminationsPlan
      .deliveryOfDeterminations .deliveryOfDeterminations deliveryOfDeterminations_every_paragraph (.ca30206 ⟨true,assessmentExample .taxpayer⟩)
  | .ca38416 => interpretationOf library deliveryOfDeterminationsCode deliveryOfDeterminationsPlan
      .deliveryOfDeterminations .deliveryOfDeterminations deliveryOfDeterminations_every_paragraph (.ca38416 ⟨true,assessmentExample .taxpayer⟩)
  | .ca40076 => interpretationOf library deliveryOfDeterminationsCode deliveryOfDeterminationsPlan
      .deliveryOfDeterminations .deliveryOfDeterminations deliveryOfDeterminations_every_paragraph (.ca40076 ⟨true,assessmentExample .electricityConsumer⟩)
  | .ca41075 => interpretationOf library deliveryOfDeterminationsCode deliveryOfDeterminationsPlan
      .deliveryOfDeterminations .deliveryOfDeterminations deliveryOfDeterminations_every_paragraph (.ca41075 ⟨true,assessmentExample .serviceUser⟩)
  | .ca46202 => interpretationOf library deliveryOfDeterminationsCode deliveryOfDeterminationsPlan
      .deliveryOfDeterminations .deliveryOfDeterminations deliveryOfDeterminations_every_paragraph (.ca46202 ⟨true,assessmentExample .feePayer⟩)
  | .ca60311 => interpretationOf library deliveryOfDeterminationsCode deliveryOfDeterminationsPlan
      .deliveryOfDeterminations .deliveryOfDeterminations deliveryOfDeterminations_every_paragraph (.ca60311 ⟨true,assessmentExample .taxpayer⟩)
  | .ca7671 => interpretationOf library deliveryOfDeterminationsCode deliveryOfDeterminationsPlan
      .deliveryOfDeterminations .deliveryOfDeterminations deliveryOfDeterminations_every_paragraph (.ca7671 ⟨true,assessmentExample .motorFuelSupplier⟩)
  | .ca8781 => interpretationOf library deliveryOfDeterminationsCode deliveryOfDeterminationsPlan
      .deliveryOfDeterminations .deliveryOfDeterminations deliveryOfDeterminations_every_paragraph (.ca8781 ⟨true,assessmentExample .fuelUser⟩)
  | .ca6486 => interpretationOf library deliveryOfDeterminationsCode deliveryOfDeterminationsPlan
      .deliveryOfDeterminations .deliveryOfDeterminations deliveryOfDeterminations_every_paragraph (.ca6486 ⟨true,assessmentExample .retailer⟩)
  | .ca30365 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca30365 notifiedDenial)
  | .ca32404 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca32404 notifiedDenial)
  | .ca38605 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca38605 notifiedDenial)
  | .ca40115 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca40115 notifiedDenial)
  | .ca41104 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca41104 {notifiedDenial with notice := assessmentExample .claimant})
  | .ca43454 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca43454 notifiedDenial)
  | .ca45654 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca45654 notifiedDenial)
  | .ca46505 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca46505 notifiedDenial)
  | .ca50142 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca50142 notifiedDenial)
  | .ca55224 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca55224 notifiedDenial)
  | .ca6906 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca6906 notifiedDenial)
  | .ca32306 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca32306 ⟨true,none,false,true,assessmentExample .taxpayer⟩)
  | .ca43307 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca43307 ⟨true,none,false,true,assessmentExample .taxpayer⟩)
  | .ca45307 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca45307 ⟨true,none,false,true,assessmentExample .taxpayer⟩)
  | .ca46357 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca46357 ⟨true,none,false,true,assessmentExample .taxpayer⟩)
  | .ca50120 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca50120 ⟨true,none,false,true,assessmentExample .taxpayer⟩)
  | .ca55087 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca55087 ⟨true,none,false,true,assessmentExample .taxpayer⟩)
  | .ca7707 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca7707 ⟨true,none,false,true,assessmentExample .taxpayer⟩)
  | .ca6515 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca6515 ⟨true,none,false,true,assessmentExample .taxpayer⟩)
  | .ca6539 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca6539 ⟨true,none,false,true,assessmentExample .taxpayer⟩)
  | .ca6566 => interpretationOf library crossReferenceNoticeCode crossReferenceNoticePlan
      .crossReferenceNotice .crossReferenceNotice crossReferenceNotice_every_paragraph (.ca6566 ⟨true,none,false,true,assessmentExample .taxpayer⟩)
  | .ca30207 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca30207 {extensionCase with notice := {extensionCase.notice with position := .taxpayer, issuer := .department}})
  | .ca32272 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca32272 {extensionCase with notice := {extensionCase.notice with position := .taxpayer, issuer := .board}})
  | .ca38417 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca38417 {extensionCase with notice := {extensionCase.notice with position := .taxpayer, issuer := .department}})
  | .ca40077 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca40077 {extensionCase with notice := {extensionCase.notice with position := .electricityConsumer, issuer := .department}})
  | .ca41076 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca41076 {extensionCase with notice := {extensionCase.notice with position := .serviceUser, issuer := .department}})
  | .ca43202 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca43202 {extensionCase with notice := {extensionCase.notice with position := .taxpayer, issuer := .department}})
  | .ca45202 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca45202 {extensionCase with notice := {extensionCase.notice with position := .feePayer, issuer := .department}})
  | .ca46203 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca46203 {extensionCase with notice := {extensionCase.notice with position := .feePayer, issuer := .department}})
  | .ca50113x1 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca50113x1 {extensionCase with notice := {extensionCase.notice with position := .feePayer, issuer := .department}})
  | .ca55062 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca55062 {extensionCase with notice := {extensionCase.notice with position := .feePayer, issuer := .department}})
  | .ca60315 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca60315 {extensionCase with notice := {extensionCase.notice with position := .taxpayer, issuer := .department}})
  | .ca7675 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca7675 {extensionCase with notice := {extensionCase.notice with position := .motorFuelSupplier, issuer := .department}})
  | .ca8782 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca8782 {extensionCase with notice := {extensionCase.notice with position := .fuelUser, issuer := .department}})
  | .ca6487 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca6487 {extensionCase with notice := {extensionCase.notice with position := .retailer, issuer := .department}})
  | .ca30208 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca30208 {extensionCase with notice := {extensionCase.notice with position := .taxpayer, issuer := .department}})
  | .ca32273 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca32273 {extensionCase with notice := {extensionCase.notice with position := .taxpayer, issuer := .board}})
  | .ca38419 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca38419 {extensionCase with notice := {extensionCase.notice with position := .taxpayer, issuer := .department}})
  | .ca40079 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca40079 {extensionCase with notice := {extensionCase.notice with position := .electricityConsumer, issuer := .department}})
  | .ca41078 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca41078 {extensionCase with notice := {extensionCase.notice with position := .serviceUser, issuer := .department}})
  | .ca43204 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca43204 {extensionCase with notice := {extensionCase.notice with position := .taxpayer, issuer := .department}})
  | .ca45203 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca45203 {extensionCase with notice := {extensionCase.notice with position := .feePayer, issuer := .department}})
  | .ca46205 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca46205 {extensionCase with notice := {extensionCase.notice with position := .feePayer, issuer := .department}})
  | .ca50113x2 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca50113x2 {extensionCase with notice := {extensionCase.notice with position := .feePayer, issuer := .department}})
  | .ca55064 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca55064 {extensionCase with notice := {extensionCase.notice with position := .feePayer, issuer := .department}})
  | .ca60317 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca60317 {extensionCase with notice := {extensionCase.notice with position := .taxpayer, issuer := .department}})
  | .ca7676 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca7676 {extensionCase with notice := {extensionCase.notice with position := .motorFuelSupplier, issuer := .department}})
  | .ca8783 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca8783 {extensionCase with notice := {extensionCase.notice with position := .fuelUser, issuer := .department}})
  | .ca6488 => interpretationOf library assessmentAndExtensionCode assessmentAndExtensionPlan
      .assessmentAndExtension .assessmentAndExtension assessmentAndExtension_every_paragraph (.ca6488 {extensionCase with notice := {extensionCase.notice with position := .retailer, issuer := .department}})

def catalog : List Code := [
  .ca11512, .ca30356, .ca32372, .ca38552, .ca43432,
  .ca45552, .ca46442, .ca50129, .ca55182, .ca60462,
  .ca60462x6, .ca7892, .ca9012, .ca9012x6, .ca6797,
  .ca19262, .ca11513, .ca11514, .ca30357, .ca30358,
  .ca32373, .ca32374, .ca38553, .ca38554, .ca43433,
  .ca43434, .ca45553, .ca45554, .ca46443, .ca46444,
  .ca50130, .ca50131, .ca55183, .ca55184, .ca60463,
  .ca60464, .ca7894, .ca7893, .ca7895, .ca9013,
  .ca9014, .ca6798, .ca6799, .ca19263, .ca7931,
  .ca7932, .ca7933, .ca7934, .ca7935, .ca19265x5,
  .ca30206, .ca38416, .ca40076, .ca41075, .ca46202,
  .ca60311, .ca7671, .ca8781, .ca6486, .ca30365,
  .ca32404, .ca38605, .ca40115, .ca41104, .ca43454,
  .ca45654, .ca46505, .ca50142, .ca55224, .ca6906,
  .ca32306, .ca43307, .ca45307, .ca46357, .ca50120,
  .ca55087, .ca7707, .ca6515, .ca6539, .ca6566,
  .ca30207, .ca32272, .ca38417, .ca40077, .ca41076,
  .ca43202, .ca45202, .ca46203, .ca50113x1, .ca55062,
  .ca60315, .ca7675, .ca8782, .ca6487, .ca30208,
  .ca32273, .ca38419, .ca40079, .ca41078, .ca43204,
  .ca45203, .ca46205, .ca50113x2, .ca55064, .ca60317,
  .ca7676, .ca8783, .ca6488]
end TaxLaw.StateProcedureAdvertisedAuctionLaw
