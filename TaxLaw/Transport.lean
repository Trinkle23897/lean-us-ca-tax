import TaxLaw.SourceReading

/-! Sales and Use Tax Law, Ch. 3.5. Characterization is per sale.
    Registration, identification, licensure and substantial similarity
    are findings under the incorporated statutes and regulations. -/
namespace TaxLaw.Transport
open Lean SourceReading

structure Scope where
  construingChapter : Bool
  contextOtherwiseRequires : Bool

def construction : Article "CA:6271" :=
  ⟨checked (·.construingChapter) (·.contextOtherwiseRequires)
    (fun _ => true) (fun _ => false) (fun x : Scope => !x.contextOtherwiseRequires)
    (by intro x _; cases x.contextOtherwiseRequires <;> rfl)⟩

def vehicle : Article "CA:6272" :=
  ⟨direct (fun _ => true) (fun vehicle670AndIdentifiedOHV : Bool × Bool =>
    vehicle670AndIdentifiedOHV.1 || vehicle670AndIdentifiedOHV.2)⟩

structure Watercraft where
  designedForWaterNavigation : Bool
  seaplane : Bool
  permanentlyFixedMechanicallyControlledCourse : Bool
  oarsOrPaddlesOnlyByDesign : Bool
  sailType : Bool
  lengthInches : Nat
  componentSoldWithIt : Bool
  deriving Repr, ToJson, FromJson

def excepted (w : Watercraft) :=
  w.seaplane || w.permanentlyFixedMechanicallyControlledCourse ||
    w.oarsOrPaddlesOnlyByDesign || (w.sailType && w.lengthInches ≤ 96)

def waterResult (w : Watercraft) :=
  let boat := w.designedForWaterNavigation && !excepted w
  (boat,boat && w.componentSoldWithIt)

theorem vessel_test (w : Watercraft) :
    Rules.Clauses w.designedForWaterNavigation (excepted w)
      (false,false) (true,w.componentSoldWithIt) (false,false) (waterResult w) := by
  unfold Rules.Clauses waterResult; grind

def vessel : Article "CA:6273" :=
  ⟨checked (·.designedForWaterNavigation) excepted (fun w => (true,w.componentSoldWithIt))
    (fun _ => (false,false)) waterResult (by intro w _; have := vessel_test w; unfold Rules.Clauses at this; grind)⟩

structure Flight where
  designedForPoweredAirNavigation : Bool
  rocketOrMissile : Bool

def aircraft : Article "CA:6274" :=
  ⟨checked (·.designedForPoweredAirNavigation) (·.rocketOrMissile)
    (fun _ => true) (fun _ => false) (fun x : Flight => !x.rocketOrMissile)
    (by intro x _; cases x.rocketOrMissile <;> rfl)⟩

/-- Mobilehomes and commercial coaches are the annually registrable ones.
    Vehicle flags may overlap. A PTI-only classification must not silently
    satisfy a test mentioning only registered or identified vehicles. -/
inductive Asset where
  | home | coach
  | vehicle (registration identificationDivision16point5 permanentTrailer : Bool)
  | vessel (undocumentedRequiringDMVRegistration : Bool)
  | aircraft | other
  deriving Repr, ToJson, FromJson, DecidableEq

def registered : Asset → Bool
  | .home | .coach => true
  | .vehicle r _ _ => r
  | _ => false
def identified : Asset → Bool
  | .vehicle _ b _ => b
  | _ => false
def trailer : Asset → Bool
  | .vehicle _ _ t => t
  | _ => false
def craft : Asset → Bool
  | .vessel _ | .aircraft => true
  | _ => false
def land (p : Asset) := registered p || identified p || trailer p
def listed (p : Asset) := land p || craft p

structure Transaction where
  asset : Asset
  retail : Bool
  inCA : Bool
  lease : Bool
  throughLicensedDealerWhoGaveNotice : Bool
  licensedManufacturerRemanufacturerDealerDismantler : Bool
  licensedLessorRetailer11615point5 : Bool
  sellerPermitRequiredForThisKind : Bool
  holderRegularlySellingVessels : Bool
  brokerCollectsSalesTaxReimbursementBetweenPrivateParties : Bool
  sellerInBusinessOfThisKind : Bool
  deriving Repr, ToJson, FromJson

inductive Retailer where
  | seller | dealerMustHoldPermitAndRemit
  deriving Repr, ToJson, DecidableEq

def byDealer (t : Transaction) := land t.asset && !t.lease && t.throughLicensedDealerWhoGaveNotice
def who (t : Transaction) := if byDealer t then Retailer.dealerMustHoldPermitAndRemit else .seller

def retailerRule : Article "CA:6275" :=
  ⟨checked (fun x => x.retail && listed x.asset) byDealer (fun _ => .seller)
      (fun _ => .dealerMustHoldPermitAndRemit) who (fun _ _ => rfl)⟩

-- §6276.1 references repealed §6276. Preserve the valuation expression
-- and guide-approval duty. Authority for its use must be separately
-- established. VehicleFlow never infers that authority.
structure Mobile where
  appliesFor6276 : Bool
  used18014 : Bool
  totalContract : Nat
  separateEscrowIncluded : Nat
  approvedModelValue : Option Nat
  approvedHighestAgeSize : Option Nat
  documentedActual : Bool

def actual (m : Mobile) := m.totalContract - m.separateEscrowIncluded

def usedPrice (m : Mobile) : Option Nat := do
  let v ← m.approvedModelValue.orElse (fun _ => m.approvedHighestAgeSize)
  if !m.documentedActual && actual m < v && m.approvedModelValue.isSome then none
  else some (min v (actual m))

def mobileRule : Article "CA:6276.1" :=
  ⟨checked (·.appliesFor6276) (·.used18014) (fun m => (true,some (actual m)))
    (fun m => (true,usedPrice m)) (fun m => (true,if m.used18014 then usedPrice m else some (actual m)))
    (by intro m _; split <;> rfl)⟩

theorem mobile_price_cap (m : Mobile) (v : Nat) (ok : usedPrice m = some v) : v ≤ actual m := by
  unfold usedPrice at ok
  cases h : m.approvedModelValue.orElse (fun _ => m.approvedHighestAgeSize) <;>
    simp only [h] at ok <;> grind

structure LeaseEnd where
  acquiredFromLessor372AtEnd : Bool
  titleAndRegistrationTransferred : Bool
  daysToThirdParty : Nat
  contraryEvidence : Bool
  usedAfterEnd : Bool

def swift (s : LeaseEnd) := s.acquiredFromLessor372AtEnd && s.titleAndRegistrationTransferred && s.daysToThirdParty ≤ 10

def resale (s : LeaseEnd) := (swift s && !s.contraryEvidence, false)

theorem no_postlease_exemption (x : LeaseEnd) :
    (resale x).2 = false ∧ ((resale x).1 = true ↔
      x.acquiredFromLessor372AtEnd = true ∧ x.titleAndRegistrationTransferred = true ∧
        x.daysToThirdParty ≤ 10 ∧ x.contraryEvidence = false) := by simp [resale,swift,and_assoc]

def buyout : Article "CA:6277" :=
  ⟨checked swift (·.contraryEvidence) (fun _ => (true,false)) (fun _ => (false,false)) resale
    (by intro x h; simp [resale,h]; cases x.contraryEvidence <;> rfl)⟩

structure Transfer where
  allOrSubstantiallyAllBusinessProperty : Bool
  similarUltimateOwnershipAfterLookThrough : Bool
  deriving Repr, ToJson, FromJson

def intact (t : Transfer) := t.allOrSubstantiallyAllBusinessProperty && t.similarUltimateOwnershipAfterLookThrough
def qualifyingTransfer (a : Asset) (q : Transfer) :=
  (registered a || identified a || craft a) && intact q

def businessRule : Article "CA:6281" :=
  ⟨direct (fun z : Asset × Transfer => qualifyingTransfer z.1 z.2) (fun _ => true)⟩

def license (s : Transaction) :=
  s.licensedManufacturerRemanufacturerDealerDismantler || s.licensedLessorRetailer11615point5 || byDealer s

def exempt82 (s : Transaction) := registered s.asset && !license s && !s.lease
def scope83 (s : Transaction) :=
  s.inCA && (identified s.asset || craft s.asset) && !s.sellerPermitRequiredForThisKind
def bar83 (s : Transaction) :=
  (identified s.asset && (s.licensedManufacturerRemanufacturerDealerDismantler || byDealer s)) ||
  (craft s.asset && s.brokerCollectsSalesTaxReimbursementBetweenPrivateParties)
def exempt83 (s : Transaction) := scope83 s && !bar83 s

def registeredRule : Article "CA:6282" :=
  ⟨checked (fun s => registered s.asset && !license s) (·.lease) (fun _ => true) (fun _ => false)
    exempt82 (by intro s h; simp only [exempt82,h]; cases s.lease <;> rfl)⟩

def craftRule : Article "CA:6283" :=
  ⟨checked scope83 bar83 (fun _ => true) (fun _ => false) exempt83
      (by intro x h; simp [exempt83,h])⟩

def permitRule : Article "CA:6284" :=
  ⟨direct (fun t => t.sellerInBusinessOfThisKind && (exempt82 t || exempt83 t))
    (fun _ => false)⟩

theorem broker_bar (t : Transaction) (b : craft t.asset)
    (c : t.brokerCollectsSalesTaxReimbursementBetweenPrivateParties) :
    exempt83 t = false := by simp [exempt83,bar83,b,c]

inductive Relation where
  | parent | grandparent | child | grandchild | spouse
  | siblings (bloodOrAdoption : Bool) (sellerAge buyerAge : Nat)
  | other
  deriving Repr, ToJson, FromJson

def relative : Relation → Bool
  | .siblings linked a b => linked && a < 18 && b < 18
  | .other => false
  | _ => true

structure Trust where
  unrestrictedSellerRevocation : Bool
  beneficialOwnershipUnchanged : Bool
  wholeReversion : Bool
  solePriceAssumesExistingLoan : Bool
  transferredItemSoleCollateral : Bool
  deriving Repr, ToJson, FromJson

def toTrust (t : Trust) := t.unrestrictedSellerRevocation && t.beneficialOwnershipUnchanged &&
  t.wholeReversion && t.solePriceAssumesExistingLoan && t.transferredItemSoleCollateral

structure Related where
  sale : Transaction
  family : Relation
  trust : Option Trust
  deriving Repr, ToJson, FromJson

def family (x : Related) := !x.sale.sellerInBusinessOfThisKind && relative x.family
def exempt85 (x : Related) := listed x.sale.asset && (family x || x.trust.any toTrust)

theorem sibling_limit (link : Bool) (a b : Nat) :
    relative (.siblings link a b) = true ↔ link = true ∧ a ≤ 17 ∧ b ≤ 17 := by
  simp only [relative,Bool.and_eq_true,decide_eq_true_eq]; grind

theorem independent_trust (x : Related) (inBusiness : x.sale.sellerInBusinessOfThisKind = true) :
    exempt85 x = (listed x.sale.asset && x.trust.any toTrust) := by simp [exempt85,family,inBusiness]

def relatedRule : Article "CA:6285" :=
  ⟨checked (fun x => listed x.sale.asset) (fun x => x.trust.any toTrust)
     family (fun _ => true) exempt85 (by intro x h; unfold exempt85; grind)⟩

end TaxLaw.Transport
