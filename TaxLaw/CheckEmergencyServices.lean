import TaxLaw.StatutoryCheck
import TaxLaw.ServiceLines

namespace TaxLaw.CheckEmergencyServices
open Lean StatutoryCheck

/-! RTC Division 2, Part 20. Questions refer to calendar year 2025. -/

def test (f : X → Bool) (x : X) : Outcome Bool := .ordinary (f x)

def identifies (p : Prop) (y : Outcome Bool) : Prop :=
  (p ∧ y = .ordinary true) ∨ (¬p ∧ y = .ordinary false)

theorem identifies_iff (y : Outcome Bool) (h : b = true ↔ p) :
    .ordinary b = y ↔ identifies p y := by
  rw [identifies, ← h]
  cases b <;> simp [eq_comm]

structure Context where
  definitionDivision : Nat
  definitionPart : Nat
  definitionChapter : Nat
  useDivision : Nat
  usePart : Nat
  contextRequiresOtherMeaning : Bool
  deriving Repr, ToJson, FromJson

def governs (x : Context) :=
  (x.definitionDivision, x.definitionPart, x.definitionChapter) == (2,20,1) &&
  (x.useDivision, x.usePart) == (2,20) && !x.contextRequiresOtherMeaning

def Construction (x : Context) : Prop :=
  x.definitionDivision = 2 ∧ x.definitionPart = 20 ∧ x.definitionChapter = 1 ∧
  x.useDivision = 2 ∧ x.usePart = 20 ∧ x.contextRequiresOtherMeaning = false

theorem construction_agrees (x : Context) (y) :
    test governs x = y ↔ identifies (Construction x) y := by
  apply identifies_iff
  simp [governs, Construction, and_assoc]

def construction := rule (fun x => identifies (Construction x))
  (test governs) construction_agrees ⟨2,20,1,2,20,false⟩

inductive Department where
  | californiaDepartmentOfTaxAndFeeAdministration
  | stateBoardOfEqualization
  | franchiseTaxBoard
  | other
  deriving Repr, ToJson, FromJson, DecidableEq

def administering (x : Department) :=
  decide (x = .californiaDepartmentOfTaxAndFeeAdministration)

theorem department_agrees (x : Department) (y) :
    test administering x = y ↔
      identifies (x = .californiaDepartmentOfTaxAndFeeAdministration) y := by
  apply identifies_iff
  simp [administering]

def department := rule (fun x => identifies (x = .californiaDepartmentOfTaxAndFeeAdministration))
  (test administering) department_agrees .californiaDepartmentOfTaxAndFeeAdministration

def departmentTable : Department → Bool
  | .californiaDepartmentOfTaxAndFeeAdministration => true
  | .stateBoardOfEqualization | .franchiseTaxBoard | .other => false

theorem department_text (x : Department) : department.run x = .ordinary (departmentTable x) := by
  cases x <;> rfl

structure Territory where
  withinCaliforniaExterior : Bool
  ownedByUnitedStates : Bool
  cededToUnitedStates : Bool
  deriving Repr, ToJson, FromJson

theorem territory_agrees (x : Territory) (y) :
    test Territory.withinCaliforniaExterior x = y ↔
      identifies (x.withinCaliforniaExterior = true) y :=
  identifies_iff y Iff.rfl

def territory := rule (fun x => identifies (x.withinCaliforniaExterior = true))
  (test Territory.withinCaliforniaExterior) territory_agrees ⟨true,true,false⟩

def territoryTable : Territory → Bool
  | ⟨true, true, _⟩ | ⟨true, _, true⟩ | ⟨true, false, false⟩ => true
  | ⟨false, _, _⟩ => false

theorem territory_text (x : Territory) : territory.run x = .ordinary (territoryTable x) := by
  obtain ⟨here, owned, ceded⟩ := x
  cases here <;> cases owned <;> cases ceded <;> rfl

structure Purchase where
  transfersTitle : Bool
  transfersPossession : Bool
  exchange : Bool
  barter : Bool
  conditional : Bool
  consideration : Bool
  deriving Repr, ToJson, FromJson

def bought (x : Purchase) :=
  x.transfersTitle || x.transfersPossession || x.exchange || x.barter

def Acquisition (x : Purchase) : Prop :=
  x.transfersTitle = true ∨ x.transfersPossession = true ∨
  x.exchange = true ∨ x.barter = true

theorem purchase_agrees (x : Purchase) (y) :
    test bought x = y ↔ identifies (Acquisition x) y := by
  apply identifies_iff
  simp [Acquisition, bought, or_assoc]

def purchase := rule (fun x => identifies (Acquisition x)) (test bought)
  purchase_agrees ⟨false,true,false,false,true,false⟩

def purchaseTable : Purchase → Bool
  | ⟨false,false,false,false,_,_⟩ => false
  | _ => true

theorem purchase_text (x : Purchase) : purchase.run x = .ordinary (purchaseTable x) := by
  obtain ⟨t,p,e,b,c,m⟩ := x
  cases t <;> cases p <;> cases e <;> cases b <;> rfl

theorem purchase_compatible (x : Purchase) (conditional consideration : Bool) :
    purchase.run {x with conditional, consideration} = purchase.run x ∧
    Telephone.purchase_41007_4.rule.run
      (SourceReading.Subject.mk (some true) (bought x, consideration)) =
      SourceReading.Decision.effect (bought x) := ⟨rfl,rfl⟩

structure Interval where
  firstMonth : Nat
  firstDay : Nat
  lastMonth : Nat
  lastDay : Nat
  deriving Repr, ToJson, FromJson

/-- Both dates are inclusive, in 2025. Partial months also incur tax under §41020. -/
def wholeMonth (x : Interval) :=
  let m := x.firstMonth
  let days := if m = 2 then 28 else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31
  decide (1 ≤ m ∧ m ≤ 12) && x.firstDay == 1 && x.lastMonth == m && x.lastDay == days

abbrev MonthLength (m d : Nat) : Prop :=
  (d = 28 ∧ m = 2) ∨ (d = 30 ∧ (m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11)) ∨
  (d = 31 ∧ (m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 8 ∨ m = 10 ∨ m = 12))

abbrev CalendarMonth (x : Interval) : Prop :=
  x.firstDay = 1 ∧ x.firstMonth = x.lastMonth ∧ MonthLength x.lastMonth x.lastDay

theorem ends_on_month_boundary (x : Interval) : wholeMonth x = true ↔ CalendarMonth x := by
  simp only [wholeMonth, CalendarMonth, MonthLength, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  split <;> (try split) <;> omega

theorem month_agrees (x : Interval) (y) :
    test wholeMonth x = y ↔ identifies (CalendarMonth x) y :=
  identifies_iff y (ends_on_month_boundary x)

def month := rule (fun x => identifies (CalendarMonth x)) (test wholeMonth)
  month_agrees ⟨2,1,2,28⟩

def monthTable (x : Interval) := decide (CalendarMonth x)

theorem month_text (x : Interval) : month.run x = .ordinary (monthTable x) := by
  change Outcome.ordinary (wholeMonth x) = .ordinary (decide (CalendarMonth x))
  have := ends_on_month_boundary x
  cases h : wholeMonth x <;> simp_all

structure TelephoneSet where
  coinOperated : Bool
  furnishedByServingCompany : Bool
  accessibleToPublic : Bool
  deriving Repr, ToJson, FromJson

def publicSet (x : TelephoneSet) :=
  x.coinOperated && x.furnishedByServingCompany && x.accessibleToPublic

def PublicTelephone (x : TelephoneSet) : Prop :=
  x.coinOperated = true ∧ x.furnishedByServingCompany = true ∧ x.accessibleToPublic = true

theorem telephone_agrees (x : TelephoneSet) (y) :
    test publicSet x = y ↔ identifies (PublicTelephone x) y := by
  apply identifies_iff
  simp [PublicTelephone, publicSet, and_assoc]

def telephone := rule (fun x => identifies (PublicTelephone x)) (test publicSet)
  telephone_agrees ⟨true,true,true⟩

def telephoneTable : TelephoneSet → Bool
  | ⟨true,true,true⟩ => true
  | _ => false

theorem telephone_text (x : TelephoneSet) : telephone.run x = .ordinary (telephoneTable x) := by
  obtain ⟨a,b,c⟩ := x
  cases a <;> cases b <;> cases c <;> rfl

inductive Charge where
  | stateTax911 | stateTax988 | oneCombinedTax | other
  deriving Repr, ToJson, FromJson, DecidableEq

def namesBoth (xs : List Charge) :=
  decide (xs = [.stateTax911, .stateTax988]) || decide (xs = [.stateTax988, .stateTax911])

def Surcharges (xs : List Charge) : Prop :=
  xs = [.stateTax911, .stateTax988] ∨ xs = [.stateTax988, .stateTax911]

theorem surcharges_agrees (xs : List Charge) (y) :
    test namesBoth xs = y ↔ identifies (Surcharges xs) y := by
  apply identifies_iff
  simp [namesBoth, Surcharges]

def surcharges := rule (fun xs => identifies (Surcharges xs)) (test namesBoth)
  surcharges_agrees [.stateTax911,.stateTax988]

def surchargeTable : List Charge → Bool
  | [.stateTax911,.stateTax988] | [.stateTax988,.stateTax911] => true
  | _ => false

theorem surcharges_text (xs : List Charge) : surcharges.run xs = .ordinary (surchargeTable xs) := by
  change Outcome.ordinary (namesBoth xs) = .ordinary (surchargeTable xs)
  cases xs with
  | nil => rfl
  | cons a ys =>
    cases ys with
    | nil => cases a <;> rfl
    | cons b zs => cases zs <;> cases a <;> cases b <;> rfl

inductive LocalBody where
  | city | county | cityAndCounty | municipalCorporation | publicDistrict | publicAuthority
  deriving Repr, ToJson, FromJson

inductive EmergencyService where
  | firefighting | police | ambulance | medical | otherEmergency
  deriving Repr, ToJson, FromJson

inductive Body where
  | stateOfCalifornia
  | localBody (kind : LocalBody) (whollyOrPartlyHere : Bool)
      (provided : Option EmergencyService) (authorized : Option EmergencyService)
  | other
  deriving Repr, ToJson, FromJson

def publicBody : Body → Bool
  | .stateOfCalifornia => true
  | .localBody _ here actual authority => here && (actual.isSome || authority.isSome)
  | .other => false

def PublicAgency : Body → Prop
  | .stateOfCalifornia => True
  | .localBody _ here actual authority => here = true ∧ (actual ≠ none ∨ authority ≠ none)
  | .other => False

theorem public_body_iff (x : Body) : publicBody x = true ↔ PublicAgency x := by
  cases x with
  | localBody _ _ a b => cases a <;> cases b <;> simp [PublicAgency, publicBody]
  | _ => simp [PublicAgency, publicBody]

theorem agency_agrees (x : Body) (y) :
    test publicBody x = y ↔ identifies (PublicAgency x) y :=
  identifies_iff y (public_body_iff x)

def agency := rule (fun x => identifies (PublicAgency x)) (test publicBody)
  agency_agrees (.localBody .publicDistrict true none (some .ambulance))

def agencyTable : Body → Bool
  | .other | .localBody _ false _ _ | .localBody _ _ none none => false
  | .stateOfCalifornia | .localBody _ true (some _) _ | .localBody _ true _ (some _) => true

theorem agency_text (x : Body) : agency.run x = .ordinary (agencyTable x) := by
  cases x with
  | localBody _ here a b => cases here <;> cases a <;> cases b <;> rfl
  | _ => rfl

inductive PersonForm where
  | individual | firm | partnership | jointVenture | limitedLiabilityCompany | association
  | cooperativeOrganization | fraternalOrganization | nonprofitOrganization | corporation
  | estate | trust | businessTrust | commonLawTrust | receiver | assigneeForCreditors
  | trustee | trusteeInBankruptcy
  deriving Repr, ToJson, FromJson, DecidableEq

structure Participant where
  form : Option PersonForm
  body : Body
  nonprofit : Bool
  hospital : Bool
  educationalOrganization : Bool
  deriving Repr, ToJson, FromJson

def individual : Participant := ⟨some .individual,.other,false,false,false⟩
def company : Participant := {individual with form := some .corporation}

def excluded (x : Participant) :=
  let nonprofit := x.nonprofit || decide (x.form = some .nonprofitOrganization)
  Telephone.excludedPerson (publicBody x.body) (nonprofit && x.hospital)
    (nonprofit && x.educationalOrganization)

def Excluded (x : Participant) : Prop :=
  PublicAgency x.body ∨ ((x.hospital = true ∨ x.educationalOrganization = true) ∧
    (x.nonprofit = true ∨ x.form = some .nonprofitOrganization))

theorem excluded_iff (x : Participant) : excluded x = true ↔ Excluded x := by
  simp only [excluded, Excluded, Telephone.excludedPerson, Bool.or_eq_true, Bool.and_eq_true,
    public_body_iff, decide_eq_true_eq]
  grind

def unlisted : String := "Identify a listed class or determine the status of the unlisted party."

def personRun (x : Participant) : Outcome Bool :=
  if excluded x then .ordinary false else if x.form.isSome then .ordinary true else .needs unlisted

def Person (x : Participant) (y : Outcome Bool) : Prop :=
  (Excluded x ∧ y = .ordinary false) ∨
  (¬Excluded x ∧ x.form ≠ none ∧ y = .ordinary true) ∨
  (¬Excluded x ∧ x.form = none ∧ y = .needs unlisted)

theorem person_agrees (x : Participant) (y) : personRun x = y ↔ Person x y := by
  rw [Person, ← excluded_iff]
  cases e : excluded x <;> cases f : x.form <;> simp [personRun, e, f, eq_comm]

def person := rule Person personRun person_agrees individual

inductive Quantity where
  | predeterminedUnits | predeterminedDollars | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure ServiceProduct where
  rightToUseMobileDevice : Bool
  mobileTelecomService153 : Bool
  informationService153 : Bool
  advancePurchaseRequired : Bool
  quantity : Quantity
  deriving Repr, ToJson, FromJson

def prepaidProduct (x : ServiceProduct) :=
  x.rightToUseMobileDevice && (x.mobileTelecomService153 || x.informationService153) &&
  x.advancePurchaseRequired && decide (x.quantity ≠ .other)

def Prepaid (x : ServiceProduct) : Prop :=
  x.rightToUseMobileDevice = true ∧
  (x.mobileTelecomService153 = true ∨ x.informationService153 = true) ∧
  x.advancePurchaseRequired = true ∧
  (x.quantity = .predeterminedUnits ∨ x.quantity = .predeterminedDollars)

theorem prepaid_iff (x : ServiceProduct) : prepaidProduct x = true ↔ Prepaid x := by
  cases q : x.quantity <;> simp [Prepaid, prepaidProduct, q, and_assoc]

def monthNeeded := "Supply a calendar month from 1 through 12 of 2025."

structure Transaction where
  month2025 : Nat
  product : ServiceProduct
  acquisition : Purchase
  buyer : Participant
  vendor : Participant
  soldToBuyer : Bool
  forResaleInRegularCourse : Bool
  bundledWithOtherServices : Bool
  deriving Repr, ToJson, FromJson

structure RetailStatus where
  prepaidServices : Bool
  retailTransaction : Bool
  prepaidConsumer : Bool
  seller : Bool
  deriving Repr, ToJson, DecidableEq

def retailCandidate (x : Transaction) :=
  bought x.acquisition && x.soldToBuyer && !x.forResaleInRegularCourse &&
  !excluded x.buyer && !excluded x.vendor

def RetailCandidate (x : Transaction) : Prop :=
  Acquisition x.acquisition ∧ x.soldToBuyer = true ∧ x.forResaleInRegularCourse = false ∧
  ¬Excluded x.buyer ∧ ¬Excluded x.vendor

theorem candidate_iff (x : Transaction) : retailCandidate x = true ↔ RetailCandidate x := by
  simp only [RetailCandidate, ← excluded_iff, retailCandidate, Acquisition, bought]
  simp [and_assoc, or_assoc]

def saleNeeded := "Establish whether an actual sale exists despite absence of consideration."

def retailRun (x : Transaction) : Outcome RetailStatus :=
  if x.month2025 = 0 ∨ x.month2025 > 12 then .needs monthNeeded
  else if !prepaidProduct x.product then .ordinary ⟨false,false,false,false⟩
  else if !retailCandidate x then .ordinary ⟨true,false,false,false⟩
  else if !x.acquisition.consideration then
    if x.month2025 < 10 then .needs saleNeeded else .special ⟨true,false,false,false⟩
  else if x.buyer.form.isNone || x.vendor.form.isNone then .needs unlisted
  else .ordinary ⟨true,true,true,true⟩

def Retail (x : Transaction) (y : Outcome RetailStatus) : Prop :=
  if 1 ≤ x.month2025 ∧ x.month2025 ≤ 12 then
    (¬Prepaid x.product ∧ y = .ordinary ⟨false,false,false,false⟩) ∨
    (Prepaid x.product ∧ ¬RetailCandidate x ∧ y = .ordinary ⟨true,false,false,false⟩) ∨
    (Prepaid x.product ∧ RetailCandidate x ∧
     ((x.acquisition.consideration = false ∧
       ((x.month2025 ≥ 10 ∧ y = .special ⟨true,false,false,false⟩) ∨
        (x.month2025 ≤ 9 ∧ y = .needs saleNeeded))) ∨
      (x.acquisition.consideration = true ∧
       ((x.buyer.form ≠ none ∧ x.vendor.form ≠ none ∧ y = .ordinary ⟨true,true,true,true⟩) ∨
        ((x.buyer.form = none ∨ x.vendor.form = none) ∧ y = .needs unlisted)))))
  else y = .needs monthNeeded

theorem retail_agrees (x : Transaction) (y) : retailRun x = y ↔ Retail x y := by
  have dates : (x.month2025 = 0 ∨ x.month2025 > 12) ↔
      ¬(1 ≤ x.month2025 ∧ x.month2025 ≤ 12) := by omega
  simp only [Retail, retailRun, dates, ← prepaid_iff, ← candidate_iff]
  by_cases d : 1 ≤ x.month2025 ∧ x.month2025 ≤ 12
  · cases p : prepaidProduct x.product <;> cases t : retailCandidate x <;> simp [d]
    all_goals try exact eq_comm
    cases c : x.acquisition.consideration
    · have e : (x.month2025 ≥ 10) ↔ ¬x.month2025 < 10 := by omega
      have f : (x.month2025 ≤ 9) ↔ x.month2025 < 10 := by omega
      by_cases early : x.month2025 < 10 <;> simp [e, f, early, eq_comm]
    · cases b : x.buyer.form <;> cases v : x.vendor.form <;> simp [eq_comm]
  · simp [d, eq_comm]

def prepaidSale : Transaction :=
  ⟨10,⟨true,false,true,true,.predeterminedDollars⟩,
   ⟨false,true,false,false,false,true⟩,individual,company,true,false,true⟩

def retail := rule Retail retailRun retail_agrees prepaidSale

theorem resale_and_bundle (x : Transaction) (b : Bool)
    (h : 1 ≤ x.month2025 ∧ x.month2025 ≤ 12) :
    retailRun {x with bundledWithOtherServices := b} = retailRun x ∧
    retailRun {x with forResaleInRegularCourse := true} =
      .ordinary ⟨prepaidProduct x.product,false,false,false⟩ := by
  constructor
  · rfl
  · have v : ¬(x.month2025 = 0 ∨ x.month2025 > 12) := by omega
    cases m : prepaidProduct x.product <;> simp [retailRun, retailCandidate, m, v]

def claimedSaleWithoutPrice : Transaction :=
  {prepaidSale with acquisition := {prepaidSale.acquisition with consideration := false}}

theorem general_purchase_and_prepaid_retail :
    bought claimedSaleWithoutPrice.acquisition = true ∧
    retailRun {claimedSaleWithoutPrice with month2025 := 9} = .needs saleNeeded ∧
    retailRun claimedSaleWithoutPrice = .special ⟨true,false,false,false⟩ ∧
    retailRun prepaidSale = .ordinary ⟨true,true,true,true⟩ := by decide +kernel

inductive PropertyKind where
  | conduit | duct | pole | wire | cable | instrument | appliance
  | otherRealEstate | fixture | otherPersonalProperty
  deriving Repr, ToJson, FromJson

structure BillingSite where
  property : PropertyKind
  ownedForTelephone : Bool
  controlledForTelephone : Bool
  operatedForTelephone : Bool
  managedForTelephone : Bool
  transmissionWires : Bool
  billingAddress : Option Territory
  deriving Repr, ToJson, FromJson

/-- The four property relationships include facilitation under PUC §233. -/
def stateAccess (x : BillingSite) :=
  x.billingAddress.any Territory.withinCaliforniaExterior &&
  (x.ownedForTelephone || x.controlledForTelephone ||
   x.operatedForTelephone || x.managedForTelephone)

def StateLine (x : BillingSite) : Prop :=
  (x.ownedForTelephone = true ∨ x.controlledForTelephone = true ∨
   x.operatedForTelephone = true ∨ x.managedForTelephone = true) ∧
  ∃ a, x.billingAddress = some a ∧ a.withinCaliforniaExterior = true

theorem state_line_iff (x : BillingSite) : stateAccess x = true ↔ StateLine x := by
  cases h : x.billingAddress <;> simp [stateAccess, StateLine, h, or_assoc, and_comm]

theorem site_agrees (x : BillingSite) (y) :
    test stateAccess x = y ↔ identifies (StateLine x) y :=
  identifies_iff y (state_line_iff x)

def localSite : BillingSite := ⟨.instrument,false,false,true,false,false,some ⟨true,false,false⟩⟩

def site := rule (fun x => identifies (StateLine x)) (test stateAccess) site_agrees localSite

def siteTable : BillingSite → Bool
  | ⟨_,false,false,false,false,_,_⟩ => false
  | ⟨_,_,_,_,_,_,some ⟨true,_,_⟩⟩ => true
  | _ => false

theorem site_text (x : BillingSite) : site.run x = .ordinary (siteTable x) := by
  obtain ⟨_,a,b,c,d,_,address⟩ := x
  cases address with
  | none => cases a <;> cases b <;> cases c <;> cases d <;> rfl
  | some loc =>
    obtain ⟨inside,_,_⟩ := loc
    cases inside <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

structure Wire where
  localExchange : Bool
  physicalSiteInCalifornia : Bool
  concurrentOutbound911 : Nat
  outbound988 : Bool
  inboundRoutingFeature : Bool
  deriving Repr, ToJson, FromJson

def wireService (x : Wire) :=
  x.localExchange && x.physicalSiteInCalifornia && (x.concurrentOutbound911 != 0 || x.outbound988)

def WireService (x : Wire) : Prop :=
  x.localExchange = true ∧ x.physicalSiteInCalifornia = true ∧
  (0 < x.concurrentOutbound911 ∨ x.outbound988 = true)

theorem wire_iff (x : Wire) : wireService x = true ↔ WireService x := by
  simp [wireService, WireService, Nat.pos_iff_ne_zero, and_assoc]

structure WireStatus where
  service : Bool
  chapterTwoLine : Bool
  concurrentLimit : Nat
  deriving Repr, ToJson, DecidableEq

def wireRun (x : Wire) : Outcome WireStatus :=
  let service := wireService x
  let chargeLine := service && !(x.inboundRoutingFeature && x.concurrentOutbound911 == 0)
  .ordinary ⟨service,chargeLine,if chargeLine then x.concurrentOutbound911 else 0⟩

def WireLaw (x : Wire) (y : Outcome WireStatus) : Prop :=
  (¬WireService x ∧ y = .ordinary ⟨false,false,0⟩) ∨
  (WireService x ∧
    ((x.inboundRoutingFeature = true ∧ x.concurrentOutbound911 = 0 ∧ y = .ordinary ⟨true,false,0⟩) ∨
     ((x.inboundRoutingFeature = false ∨ x.concurrentOutbound911 ≠ 0) ∧
       y = .ordinary ⟨true,true,x.concurrentOutbound911⟩)))

theorem wire_agrees (x : Wire) (y) : wireRun x = y ↔ WireLaw x y := by
  simp only [WireLaw, ← wire_iff]
  cases s : wireService x <;> cases f : x.inboundRoutingFeature <;>
    cases n : x.concurrentOutbound911 <;> simp [wireRun, s, f, n, eq_comm]

def wire := rule WireLaw wireRun wire_agrees ⟨true,true,3,false,false⟩

def wireTable : Wire → WireStatus
  | ⟨true,true,n+1,_,_⟩ => ⟨true,true,n+1⟩
  | ⟨true,true,0,true,false⟩ => ⟨true,true,0⟩
  | ⟨true,true,0,true,true⟩ => ⟨true,false,0⟩
  | _ => ⟨false,false,0⟩

theorem wire_text (x : Wire) : wire.run x = .ordinary (wireTable x) := by
  obtain ⟨localService,here,n,other,inbound⟩ := x
  cases localService <;> cases here <;> cases n <;> cases other <;> cases inbound <;>
    simp [wire, rule, wireRun, wireTable, wireService]

structure Wireless where
  telecomProvidedToEndUser : Bool
  primaryUseInCalifornia : Bool
  outbound911 : Bool
  outbound988 : Bool
  product : ServiceProduct
  mobileTelecomEndUser : Bool
  assignedNumbers : Nat
  deriving Repr, ToJson, FromJson

def wirelessService (x : Wireless) :=
  x.telecomProvidedToEndUser && x.primaryUseInCalifornia && !prepaidProduct x.product &&
    (x.outbound911 || x.outbound988)

def WirelessService (x : Wireless) : Prop :=
  x.telecomProvidedToEndUser = true ∧ x.primaryUseInCalifornia = true ∧
  ¬Prepaid x.product ∧ (x.outbound911 = true ∨ x.outbound988 = true)

theorem wireless_iff (x : Wireless) : wirelessService x = true ↔ WirelessService x := by
  simp [wirelessService, WirelessService, ← prepaid_iff, and_assoc]

structure WirelessStatus where
  service : Bool
  perAssignedMobileNumber911and988 : Option (Nat × Nat)
  regulationCountFromOctober : Nat
  deriving Repr, ToJson, DecidableEq

def wirelessRun (x : Wireless) : Outcome WirelessStatus :=
  let service := wirelessService x
  .ordinary ⟨service, if service && x.mobileTelecomEndUser then some (1,1) else none,
    if service && x.outbound911 then x.assignedNumbers else 0⟩

def WirelessLaw (x : Wireless) (y : Outcome WirelessStatus) : Prop :=
  (¬WirelessService x ∧ y = .ordinary ⟨false,none,0⟩) ∨
  (WirelessService x ∧
    y = .ordinary ⟨true,if x.mobileTelecomEndUser then some (1,1) else none,
      if x.outbound911 then x.assignedNumbers else 0⟩)

theorem wireless_agrees (x : Wireless) (y) :
    wirelessRun x = y ↔ WirelessLaw x y := by
  rw [WirelessLaw, ← wireless_iff]
  cases s : wirelessService x <;> simp [wirelessRun, s] <;> exact eq_comm

def oneNumber : Wireless :=
  ⟨true,true,true,true,⟨true,true,false,false,.other⟩,true,1⟩

def wireless := rule WirelessLaw wirelessRun wireless_agrees oneNumber

structure InternetVoice where
  twoWayRealtimeIPAtUser : Bool
  broadbandRequiredAtUser : Bool
  receivesAndTerminatesSwitchedCalls : Bool
  requiresCompatibleEquipment : Bool
  supplierConvertsTCPWhenNecessary : Bool
  fccRequires911 : Bool
  primaryUseInCalifornia : Bool
  inboundRoutingFeature : Bool
  directAccess911 : Bool
  concurrentOutbound911 : Nat
  deriving Repr, ToJson, FromJson

def internetService (x : InternetVoice) :=
  Telephone.voip x.twoWayRealtimeIPAtUser x.broadbandRequiredAtUser
    x.receivesAndTerminatesSwitchedCalls x.requiresCompatibleEquipment
    x.supplierConvertsTCPWhenNecessary x.fccRequires911

def InternetService (x : InternetVoice) : Prop :=
  x.twoWayRealtimeIPAtUser = true ∧ x.broadbandRequiredAtUser = true ∧
  x.receivesAndTerminatesSwitchedCalls = true ∧
  (x.requiresCompatibleEquipment = true ∨ x.supplierConvertsTCPWhenNecessary = true ∨
   x.fccRequires911 = true)

theorem internet_iff (x : InternetVoice) : internetService x = true ↔ InternetService x := by
  simp [internetService, InternetService, Telephone.voip, and_assoc, or_assoc]

inductive Line where
  | fixed (service : Wire)
  | cellular (service : Wireless)
  | voip (service : InternetVoice)
  | other
  deriving Repr, ToJson, FromJson

def accessLine : Line → Bool
  | .fixed x => wireService x
  | .cellular x => wirelessService x
  | .voip x => internetService x
  | .other => false

def AccessLine : Line → Prop
  | .fixed x => WireService x
  | .cellular x => WirelessService x
  | .voip x => InternetService x
  | .other => False

theorem access_iff (x : Line) : accessLine x = true ↔ AccessLine x := by
  cases x <;> simp [accessLine, AccessLine, wire_iff, wireless_iff, internet_iff]

theorem access_agrees (x : Line) (y) :
    test accessLine x = y ↔ identifies (AccessLine x) y :=
  identifies_iff y (access_iff x)

def access := rule (fun x => identifies (AccessLine x)) (test accessLine)
  access_agrees (.cellular oneNumber)

/-! Initial liability on a direct postpaid subscription. Exclusions test the
    line and both parties. A prior payment settles the liability separately. -/

inductive Protection where
  | none
  | unitedStatesOrUnincorporatedInstrumentality
  | whollyUSOwnedIncorporatedInstrumentality
  | stateOfUnion | americanNationalRedCross
  | insurerTaxedUnderArticleXIIISection28
  | enrolledIndianSubscribingWithinIndianCountry
  | federalCreditUnion
  | otherProhibitionUnder41027 | rulingPending
  deriving Repr, ToJson, FromJson, DecidableEq

def isProtected : Protection → Bool
  | .none | .rulingPending => false
  | _ => true

structure Subscription where
  month2025 : Nat
  line : Line
  site : BillingSite
  subscriber : Participant
  provider : Participant
  rightSubscribedAndLineSupplied : Bool
  chargesBilled : Bool
  suppliesLifelineService : Bool
  connectedPhone : Option TelephoneSet
  commonCarrierWideAreaBusinessService : Bool
  protection : Protection
  subscribedLinesBeforeOctober : Option Nat
  deriving Repr, ToJson, FromJson

def usable : Line → Bool
  | .fixed w => !(w.inboundRoutingFeature && w.concurrentOutbound911 == 0)
  | .voip v => v.primaryUseInCalifornia && (!v.inboundRoutingFeature || v.directAccess911)
  | .cellular _ => true
  | .other => false

def Usable : Line → Prop
  | .fixed w => w.inboundRoutingFeature = false ∨ 0 < w.concurrentOutbound911
  | .voip v => v.primaryUseInCalifornia = true ∧
      (v.inboundRoutingFeature = false ∨ v.directAccess911 = true)
  | .cellular _ => True
  | .other => False

theorem usable_iff (x : Line) : usable x = true ↔ Usable x := by
  cases x <;> simp [usable, Usable, Nat.pos_iff_ne_zero]

def billable (x : Subscription) :=
  x.rightSubscribedAndLineSupplied && accessLine x.line && stateAccess x.site && usable x.line &&
  x.chargesBilled && !x.suppliesLifelineService && !x.connectedPhone.any publicSet &&
  !(x.commonCarrierWideAreaBusinessService && decide (10 ≤ x.month2025)) &&
  !isProtected x.protection &&
  !excluded x.subscriber && !excluded x.provider

def Basis (x : Subscription) : Prop :=
  x.rightSubscribedAndLineSupplied = true ∧ AccessLine x.line ∧ StateLine x.site ∧ Usable x.line ∧
  x.chargesBilled = true ∧ x.suppliesLifelineService = false ∧
  (∀ p, x.connectedPhone = some p → ¬PublicTelephone p) ∧
  (x.commonCarrierWideAreaBusinessService = false ∨ x.month2025 < 10) ∧
  (x.protection = .none ∨ x.protection = .rulingPending) ∧
  ¬Excluded x.subscriber ∧ ¬Excluded x.provider

theorem billable_iff (x : Subscription) : billable x = true ↔ Basis x := by
  have ph : x.connectedPhone.any publicSet = false ↔
      ∀ p, x.connectedPhone = some p → ¬PublicTelephone p := by
    cases x.connectedPhone <;> simp [PublicTelephone, publicSet]
  have immune : isProtected x.protection = false ↔
      x.protection = .none ∨ x.protection = .rulingPending := by
    cases x.protection <;> simp [isProtected]
  simp only [Basis, ← access_iff, ← state_line_iff, ← usable_iff, ← excluded_iff, ← ph, ← immune]
  simp [billable, and_assoc]

def capacity : Line → Nat
  | .fixed w => w.concurrentOutbound911
  | .voip v => v.concurrentOutbound911
  | .cellular w => w.assignedNumbers
  | .other => 0

def count2437 : Line → Nat
  | .cellular w => if w.outbound911 then w.assignedNumbers else 0
  | line => capacity line

def conflict988 := "A 988-only wireless number meets §41007.3; 18 CCR §2437(a) counts only 911 numbers."
def conflict911 := "§41007.2 covers 911-only wireline service; 18 CCR §2436(a)(28) says 911 and 988."

def clarification (x : Subscription) : Option String :=
  if x.protection = .rulingPending then some "§41049: collection awaits an exemption ruling."
  else if x.commonCarrierWideAreaBusinessService && x.month2025 < 10 then
    some "Check authority for the carrier's wide-area exemption before 18 CCR §2438(e)."
  else if x.subscriber.form.isNone || x.provider.form.isNone then some unlisted
  else if x.month2025 < 10 && x.subscribedLinesBeforeOctober.isNone then
    some "Supply the subscribed line count for the pre-October month."
  else match x.line with
  | .fixed w =>
    if x.month2025 ≥ 10 && w.concurrentOutbound911 > 0 && !w.outbound988 then some conflict911
    else none
  | .cellular w =>
    if !w.mobileTelecomEndUser || w.assignedNumbers == 0 then
      some "Establish the applicable mobile end-user line numbers."
    else if x.month2025 ≥ 10 && !w.outbound911 && w.outbound988 then some conflict988
    else none
  | _ => none

def assessedLines (x : Subscription) :=
  if x.month2025 < 10 then min (x.subscribedLinesBeforeOctober.getD 0) (capacity x.line)
  else count2437 x.line

structure Monthly where
  serviceUser : Bool
  serviceSupplier : Bool
  taxableLines : Nat
  imposed911Cents : Nat
  imposed988Cents : Nat
  deriving Repr, ToJson, DecidableEq

def initial (n : Nat) : Monthly :=
  let (a,b) := Telephone.amounts n
  ⟨n != 0,n != 0,n,a,b⟩

def subscriptionRun (x : Subscription) : Outcome Monthly :=
  if x.month2025 = 0 ∨ x.month2025 > 12 then .needs monthNeeded
  else if !billable x then .ordinary (initial 0)
  else match clarification x with
  | some reason => .needs reason
  | none => .ordinary (initial (assessedLines x))

def chargeCount (x : Subscription) :=
  if x.month2025 ≥ 10 then count2437 x.line else
    let n := x.subscribedLinesBeforeOctober.getD 0
    if capacity x.line < n then capacity x.line else n

def MonthlyLaw (x : Subscription) (y : Outcome Monthly) : Prop :=
  if 1 ≤ x.month2025 ∧ x.month2025 ≤ 12 then
    (¬Basis x ∧ y = .ordinary ⟨false,false,0,0,0⟩) ∨
    (Basis x ∧
      match clarification x with
      | some r => y = .needs r
      | none =>
        let n := chargeCount x
        y = .ordinary ⟨decide (0 < n),decide (0 < n),n,n*41,n*8⟩)
  else y = .needs monthNeeded

theorem initial_charges (n : Nat) :
    initial n = ⟨decide (0 < n),decide (0 < n),n,n*41,n*8⟩ := by
  have hn : (n != 0) = decide (0 < n) := by cases n <;> simp
  simp [initial, Telephone.amounts, hn, Nat.mul_comm]

theorem count_by_month (x : Subscription) : assessedLines x = chargeCount x := by
  unfold assessedLines chargeCount
  split <;> split <;> simp_all <;> (try split) <;> omega

theorem subscription_agrees (x : Subscription) (y) :
    subscriptionRun x = y ↔ MonthlyLaw x y := by
  have dates : (x.month2025 = 0 ∨ x.month2025 > 12) ↔
      ¬(1 ≤ x.month2025 ∧ x.month2025 ≤ 12) := by omega
  simp only [subscriptionRun, MonthlyLaw, dates, ← billable_iff]
  by_cases d : 1 ≤ x.month2025 ∧ x.month2025 ≤ 12
  · cases b : billable x <;> cases clarification x <;>
      simp [d, initial_charges, count_by_month] <;> exact eq_comm
  · simp [d, eq_comm]

def ordinaryMonth : Subscription :=
  ⟨10,.cellular oneNumber, localSite,individual,company,true,true,false,none,false,.none,some 1⟩

def subscription := rule MonthlyLaw subscriptionRun subscription_agrees ordinaryMonth

def only988 : Wireless := {oneNumber with outbound911 := false}

theorem wireless_october_count :
    wirelessRun only988 = .ordinary ⟨true,some (1,1),0⟩ ∧
    subscriptionRun {ordinaryMonth with line := .cellular only988, month2025 := 9} =
      .ordinary ⟨true,true,1,41,8⟩ ∧
    subscriptionRun {ordinaryMonth with line := .cellular only988} = .needs conflict988 ∧
    subscriptionRun ordinaryMonth = .ordinary ⟨true,true,1,41,8⟩ := by decide +kernel

theorem monthly_exclusions (x : Subscription) (h : 1 ≤ x.month2025 ∧ x.month2025 ≤ 12)
    (e : x.chargesBilled = false ∨ x.suppliesLifelineService = true ∨
        (∃ p, x.connectedPhone = some p ∧ PublicTelephone p) ∨
        Excluded x.subscriber ∨ Excluded x.provider) :
    subscriptionRun x = .ordinary ⟨false,false,0,0,0⟩ := by
  apply (subscription_agrees x _).mpr
  simp only [MonthlyLaw, ite_eq_left h]
  left
  refine ⟨?_, trivial⟩
  unfold Basis
  grind

def conjunctiveWire (x : Wire) :=
  x.localExchange && x.physicalSiteInCalifornia && x.concurrentOutbound911 != 0 && x.outbound988

theorem wire_definitions_differ (w : Wire) :
    wireService w ≠ conjunctiveWire w ↔
      w.localExchange = true ∧ w.physicalSiteInCalifornia = true ∧
        ((w.concurrentOutbound911 > 0 ∧ w.outbound988 = false) ∨
         (w.concurrentOutbound911 = 0 ∧ w.outbound988 = true)) := by
  obtain ⟨localService, here, n, other, feature⟩ := w
  cases localService <;> cases here <;> cases n <;> cases other <;>
    simp [wireService, conjunctiveWire]

def threePaths : Wire := ⟨true,true,3,false,false⟩
def fixedMonth : Subscription :=
  {ordinaryMonth with line := .fixed threePaths, subscribedLinesBeforeOctober := some 3}

theorem wire_october_count :
    subscriptionRun {fixedMonth with month2025 := 9} = .ordinary ⟨true,true,3,123,24⟩ ∧
    subscriptionRun fixedMonth = .needs conflict911 ∧
    initial (if conjunctiveWire threePaths then assessedLines fixedMonth else 0) =
      ⟨false,false,0,0,0⟩ ∧
    subscriptionRun {fixedMonth with line := .fixed {threePaths with outbound988 := true}} =
      .ordinary ⟨true,true,3,123,24⟩ := by decide +kernel

end TaxLaw.CheckEmergencyServices
