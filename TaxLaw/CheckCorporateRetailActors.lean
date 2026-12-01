import TaxLaw.CheckCorporateRetailTransaction

namespace TaxLaw.CheckCorporate
open StatutoryCheck Lean

inductive SalesAgent where
  | salesman | representative | peddler | canvasser | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Principal where
  | dealer | distributor | supervisor | employer | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Agency under §6015(b) can apply to a person selling on their
    own account. The power to designate and its exercise are distinct. -/
structure AgentOrder where
  intermediary : SalesAgent
  source : Principal
  operatingUnderOrObtainingGoodsFromSource : Bool
  boardFindsNecessaryForEfficientAdministration : Bool
  boardTreatsIntermediaryAsAgent : Bool
  boardTreatsSourceAsRetailer : Bool
  deriving Repr, ToJson, FromJson

structure Vendor where
  work : GoodsLaw.Occupation
  exchange : Exchange
  otherRetailSalesOfTangibleProperty : Nat
  businessOfRetailAuctionsForSelfOrOthers : Bool
  businessOfSalesOrAuctionsForStorageUseOrConsumption : Bool
  raceOrganizerUnderBusinessProfessionsCode : Bool
  horseClaimedAtMeeting : Bool
  newspaperDeliveryForPublisherOrDistributor : Bool
  currentItemIsNewspaperOnThisRoute : Bool
  agentOrder : AgentOrder
  deriving Repr, ToJson, FromJson

def carrierDelivery (v : Vendor) :=
  v.newspaperDeliveryForPublisherOrDistributor && v.currentItemIsNewspaperOnThisRoute

def mandate (v : Vendor) :=
  let p := v.agentOrder
  p.intermediary != .other && p.source != .other && p.operatingUnderOrObtainingGoodsFromSource &&
    !(carrierDelivery v) && p.boardFindsNecessaryForEfficientAdministration

def MayDesignate (v : Vendor) :=
  ¬carrierDelivery v ∧
   v.agentOrder.boardFindsNecessaryForEfficientAdministration ∧
   v.agentOrder.operatingUnderOrObtainingGoodsFromSource ∧
   v.agentOrder.intermediary ∈ [SalesAgent.salesman,.representative,.peddler,.canvasser] ∧
   v.agentOrder.source ∈ [Principal.dealer,.distributor,.supervisor,.employer]

theorem discretionary_authority (v : Vendor) : mandate v ↔ MayDesignate v := by
  have agents (a : SalesAgent) : a ≠ .other ↔ a ∈ [SalesAgent.salesman,.representative,.peddler,.canvasser] := by
    cases a <;> simp
  have sources (a : Principal) : a ≠ .other ↔ a ∈ [Principal.dealer,.distributor,.supervisor,.employer] := by
    cases a <;> simp
  unfold mandate MayDesignate
  rw [← agents, ← sources]
  simp
  grind

def ordinarySeller (v : Vendor) :=
  (GoodsLaw.seller v.work && (soldAtRetail v.exchange || v.otherRetailSalesOfTangibleProperty > 0)) ||
  v.businessOfRetailAuctionsForSelfOrOthers || v.businessOfSalesOrAuctionsForStorageUseOrConsumption ||
  (v.raceOrganizerUnderBusinessProfessionsCode && v.horseClaimedAtMeeting)

def OrdinarySeller (v : Vendor) :=
  (GoodsLaw.commercial v.work ∧ v.work.sells ∧ GoodsLaw.tangible v.work.object ∧
    v.work.kindWouldBeIncludedIfRetailed ∧ (0 < v.otherRetailSalesOfTangibleProperty ∨ Retail v.exchange)) ∨
  (v.raceOrganizerUnderBusinessProfessionsCode ∧ v.horseClaimedAtMeeting) ∨
  v.businessOfRetailAuctionsForSelfOrOthers ∨ v.businessOfSalesOrAuctionsForStorageUseOrConsumption

theorem regular_seller (v : Vendor) : ordinarySeller v ↔ OrdinarySeller v := by
  have seller := (GoodsLaw.never_retailed v.work _).mp rfl
  unfold GoodsLaw.Identifies at seller
  simp [ordinarySeller,OrdinarySeller,seller,disposing_of_goods]
  grind

structure VendorResult where
  authorityToTreatAsAgentAndDesignateSource : Bool
  regardedAsAgent : Bool
  namedRetailer : GoodsLaw.Account
  deriving DecidableEq, Repr, ToJson

def vendorFindings (v : Vendor) : VendorResult :=
  let named := if carrierDelivery v then
      GoodsLaw.Account.publisherOrDistributorNotCarrier v.exchange.retailPriceCents
    else if mandate v && v.agentOrder.boardTreatsSourceAsRetailer then .designatedPrincipal
    else if ordinarySeller v then .sellerAuctioneerOrRaceOrganizer
    else .noRetailerHere
  ⟨mandate v,mandate v && v.agentOrder.boardTreatsIntermediaryAsAgent,named⟩

def Identity (v : Vendor) : GoodsLaw.Account → Prop
  | .publisherOrDistributorNotCarrier n => carrierDelivery v ∧ n = v.exchange.retailPriceCents
  | .designatedPrincipal => MayDesignate v ∧ v.agentOrder.boardTreatsSourceAsRetailer
  | .sellerAuctioneerOrRaceOrganizer => ¬carrierDelivery v ∧
       ¬(MayDesignate v ∧ v.agentOrder.boardTreatsSourceAsRetailer) ∧ OrdinarySeller v
  | .noRetailerHere => ¬carrierDelivery v ∧
       ¬(MayDesignate v ∧ v.agentOrder.boardTreatsSourceAsRetailer) ∧ ¬OrdinarySeller v

def Class6015 (v : Vendor) (r : VendorResult) :=
  Identity v r.namedRetailer ∧
    (r.authorityToTreatAsAgentAndDesignateSource ↔ MayDesignate v) ∧
    (r.regardedAsAgent ↔ MayDesignate v ∧ v.agentOrder.boardTreatsIntermediaryAsAgent)

theorem designated_or_actual (v : Vendor) (r : VendorResult) :
    vendorFindings v = r ↔ Class6015 v r := by
  have no : mandate v → ¬carrierDelivery v :=
    fun h => ((discretionary_authority v).1 h).1
  obtain ⟨a,r,m⟩ := r
  cases m <;>
    simp [vendorFindings,Class6015,Identity,←discretionary_authority,←regular_seller] <;> grind

def runVendor (v : Vendor) : Outcome VendorResult :=
  requireFacts (tradeDates v.exchange) tradeGap (.ordinary (vendorFindings v))

def LawVendor (v : Vendor) (y : Outcome VendorResult) :=
  Supported (tradeDates v.exchange) tradeGap (Determination True False (Class6015 v) y) y

theorem determine_vendor (v : Vendor) (y : Outcome VendorResult) :
    runVendor v = y ↔ LawVendor v y := by
  apply supported Iff.rfl
  cases y <;> simp [Determination,designated_or_actual]

def bookseller : Vendor :=
  ⟨bookSeller,bookstore,0,false,false,false,false,false,false,⟨.other,.other,false,false,false,false⟩⟩

def sellerRole := rule LawVendor runVendor determine_vendor bookseller

theorem newspaper_carrier_not_vendor (v : Vendor) (d : carrierDelivery v) :
    vendorFindings v = ⟨false,false,.publisherOrDistributorNotCarrier v.exchange.retailPriceCents⟩ := by
  simp [vendorFindings,mandate,d]

theorem other_work_does_not_make_book_a_newspaper :
    let v := { bookseller with newspaperDeliveryForPublisherOrDistributor := true }
    (vendorFindings v).namedRetailer = .sellerAuctioneerOrRaceOrganizer ∧
    (vendorFindings {v with currentItemIsNewspaperOnThisRoute := true}).namedRetailer =
       .publisherOrDistributorNotCarrier 3200 := by decide +kernel

end TaxLaw.CheckCorporate
