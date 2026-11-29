import California.Sales

namespace TaxLaw.Retail
open California California.Sales Lean
/-! Ordinary tangible merchandise with tax-exclusive prices in cents.
    No service-only, special excise tax, tax-included price, lease or vending. -/

structure Price where
  money : Nat
  nonCashAndCredits : Nat := 0
  servicesPartOfSale : Nat := 0
  installation : Nat := 0
  cashDiscountTaken : Nat := 0
  freight : Nat := 0
  separatelyStatedDirectShipment : Bool := false
  retailerTransportOrDeliveredPrice : Bool := false
  afterSale : Bool := false
  reasonableChargeOrCarrierCost : Nat := 0
  deriving Repr, ToJson, FromJson

def freightExclusion (p : Price) :=
  if p.separatelyStatedDirectShipment && (!p.retailerTransportOrDeliveredPrice || p.afterSale)
    then min p.freight p.reasonableChargeOrCarrierCost else 0

def salePrice (p : Price) :=
  p.money + p.nonCashAndCredits + p.servicesPartOfSale + p.freight -
    freightExclusion p - p.cashDiscountTaken

theorem freight_cap (p : Price) :
    freightExclusion p ≤ p.freight ∧ freightExclusion p ≤ p.reasonableChargeOrCarrierCost := by
  unfold freightExclusion; split <;> omega

theorem delivered_condition (p : Price) (delivered : p.retailerTransportOrDeliveredPrice = true)
    (prior : p.afterSale = false) : freightExclusion p = 0 := by
  simp [freightExclusion, delivered, prior]

theorem installation_excluded (p : Price) (amount : Nat) :
    salePrice {p with installation := amount} = salePrice p := by rfl

structure Certificate where
  forResale : Bool
  takenInGoodFaith : Bool
  buyerSellsTangibleGoods : Bool
  buyerHoldsPermit : Bool
  signedNameAddressPermitNumber : Bool
  describesOrdinaryGoods : Bool
  substantiallyInRequiredForm : Bool
  deriving Repr, ToJson, FromJson

def resaleProof (c : Certificate) :=
  c.forResale && c.takenInGoodFaith && c.buyerSellsTangibleGoods && c.buyerHoldsPermit &&
  c.signedNameAddressPermitNumber && c.describesOrdinaryGoods && c.substantiallyInRequiredForm

theorem certificate_conditions (c : Certificate) :
    resaleProof c = true ↔ c.forResale = true ∧ c.takenInGoodFaith = true ∧
      c.buyerSellsTangibleGoods = true ∧ c.buyerHoldsPermit = true ∧
      c.signedNameAddressPermitNumber = true ∧ c.describesOrdinaryGoods = true ∧
      c.substantiallyInRequiredForm = true := by simp [resaleProof, and_assoc]

inductive Hygiene where
  | diapers (intendedForChildren : Bool) | tampon | sponge | cup
  | napkin (primarilyDesigned labeled : Bool) | other
  deriving Repr, ToJson, FromJson, DecidableEq

def hygieneExempt (date : Nat) (p : Hygiene) : Bool :=
  date ≥ 20200101 &&
    match p with
    | .diapers children => children
    | .tampon | .sponge | .cup => true
    | .napkin design label => design && label
    | .other => false

theorem hygiene_scope (date : Nat) (p : Hygiene) :
    hygieneExempt date p = true ↔ 20200101 ≤ date ∧
      (p = .diapers true ∨ p = .tampon ∨ p = .sponge ∨ p = .cup ∨ p = .napkin true true) := by
  cases p <;> simp [hygieneExempt]

inductive Delivery where
  | prescription (authorized registeredPharmacist lawful : Bool)
  | licensedToOwnPatient | healthFacilityOnOrder | soldForTreatmentToProvider
  | publicProvider | freeByManufacturerOrDistributor | other
  deriving Repr, ToJson, FromJson

def medicine (isMedicine connected : Bool) (route : Delivery) : Bool :=
  isMedicine && connected && match route with
    | .prescription a p l => a && p && l
    | .other => false
    | _ => true

theorem prescription (m treatment a p lawful : Bool) :
    medicine m treatment (.prescription a p lawful) = true ↔
      m = true ∧ treatment = true ∧ a = true ∧ p = true ∧ lawful = true := by
  simp [medicine, and_assoc]

inductive FoodKind where
  | ordinary | bakery | beverage | soupOrBroth | combination
  deriving DecidableEq, Repr, FromJson, ToJson

def hot (kind : FoodKind) (preparedHot aboveAmbient pricedSeparately : Bool) :=
  preparedHot && aboveAmbient && !(pricedSeparately && (kind == .bakery || kind == .beverage))

theorem hot_exception (hotSale ambient : Bool) :
    hot .bakery hotSale ambient true = false ∧ hot .beverage hotSale ambient true = false ∧
      hot .soupOrBroth true true true = true := by simp [hot]

theorem food_accounting (f : Food) (e : f.separateAccountingElection = true) :
    foodExempt f = true ↔ f.eligibleFood = true ∧ f.servedMeal = false ∧
    f.tableService = false ∧ f.driveIn = false ∧ f.nonExceptedAdmission = false ∧
    f.taxableHot = false := by simp [foodExempt, e, and_assoc]

inductive EquipmentKind where
  | machinery | controls | pollutionCompliant | specialIntegralBuilding
  | consumable (months : Nat) | furniture | inventory | extraction | finishedStorage | other
  deriving Repr, FromJson, ToJson

def assetQualifies : EquipmentKind → Bool
  | .machinery | .controls | .pollutionCompliant | .specialIntegralBuilding => true
  | .consumable months => decide (months ≥ 12)
  | _ => false

structure Equipment where
  /-- 2012 NAICS 4 digits for manufacturing and 6 for energy/R&D. -/
  industry : Nat
  primarilyInIndustry : Bool
  disqualifiedApportioningTrade : Bool
  certificate : Bool
  kind : EquipmentKind
  qualifyingHours : Nat
  totalHours : Nat
  primarilyAdministrative : Bool
  priorGroupCents : Nat
  deriving Repr, ToJson, FromJson

def industry (code : Nat) : Bool :=
  (3111 ≤ code && code ≤ 3399) || (221111 ≤ code && code ≤ 221118) ||
    code == 221122 || code == 541711 || code == 541712

def qualified (e : Equipment) : Bool :=
  industry e.industry && e.primarilyInIndustry && !e.disqualifiedApportioningTrade &&
    e.certificate && assetQualifies e.kind && !e.primarilyAdministrative &&
    e.totalHours > 0 && e.qualifyingHours ≤ e.totalHours && 2*e.qualifyingHours ≥ e.totalHours

theorem equipment_denied (e : Equipment)
    (h : e.certificate = false ∨ 2*e.qualifyingHours < e.totalHours ∨ e.primarilyAdministrative = true) :
    qualified e = false := by
  rcases h with hc|hh|ha
  · simp [qualified,hc]
  · simp [qualified,Nat.not_le.mpr hh]
  · simp [qualified,ha]

/-- Recapture removes the allowed partial exemption within the first year.
    Date comparison is for a 2025 purchase with a valid anniversary. -/
def clawback (purchased change : Date) (removedOrDisqualified : Bool)
    (base partialBaseCents rate : Nat) :=
  if removedOrDisqualified && purchased.stamp ≤ change.stamp &&
      change.stamp < purchased.stamp + 10000 then
    gross base 0 rate - gross base partialBaseCents rate else 0

theorem no_clawback (p c : Date) (changed : Bool) (b e r : Nat)
    (late : p.stamp + 10000 ≤ c.stamp) : clawback p c changed b e r = 0 := by
  simp [clawback, Nat.not_lt.mpr late]

inductive Goods where
  | ordinary
  | resale (doc : Certificate)
  | hygiene (kind : Hygiene)
  | drug (statutoryMedicine humanTreatment : Bool) (route : Delivery)
  | food (facts : Food) (category : FoodKind) (heated aboveAmbient separate : Bool)
  | equipment (facts : Equipment)
  deriving Repr, ToJson, FromJson

def treatment (date : Date) : Goods → Except String Treatment
  | .ordinary => .ok .ordinary
  | .resale cert =>
    if resaleProof cert then .ok .forResale else .error "Establish resale or retail by other evidence"
  | .hygiene k => .ok (if hygieneExempt date.stamp k then .otherExemptionEstablished else .ordinary)
  | .drug m h r => .ok (if medicine m h r then .qualifyingMedicine else .ordinary)
  | .food f k heated ambient priced =>
    if f.taxableHot != hot k heated ambient priced then .error "Hot-food declaration conflicts with §6359(e)"
    else .ok (.food f)
  | .equipment e =>
    if e.totalHours = 0 || e.qualifyingHours > e.totalHours then .error "Review equipment use time"
    else .ok (if qualified e then .qualifiedEquipment e.priorGroupCents else .ordinary)

end TaxLaw.Retail
