import TaxLaw.VehicleFlow

/-! 2025 Sales and Use Tax Law. §6006(g) and §6010(e) contain
    parallel lease tests. A test of rental receipts does not
    determine the grantor's tax on acquisition. -/
namespace TaxLaw.Leases
open Lean SourceReading

structure Contract where
  chargesCentsForOneAgreement : List Nat
  durationMinutes : Nat
  onlyAtGrantorsPremisesOrBusiness : Bool
  fixedTerm : Bool
  stateOrLocalBodySubjectToAppropriations : Bool
  titleAtCompletionOrNominalOption : Bool
  deriving Repr, ToJson, FromJson

def shortUse (x : Contract) :=
  x.durationMinutes < 1440 && x.chargesCentsForOneAgreement.sum < 2000 && x.onlyAtGrantorsPremisesOrBusiness

def security (x : Contract) :=
  (x.fixedTerm || x.stateOrLocalBodySubjectToAppropriations) && x.titleAtCompletionOrNominalOption

inductive Form where
  | lease | shortPrivilege | saleFromInception
  deriving Repr, DecidableEq, ToJson

-- Input is a rental, hire, license or lease-designated contract.
def classify (x : Contract) :=
  if security x then Form.saleFromInception else if shortUse x then .shortPrivilege else .lease

theorem premises_limit (x : Contract) :
    classify x = .shortPrivilege ↔ security x = false ∧ x.durationMinutes < 1440 ∧
      x.chargesCentsForOneAgreement.sum < 2000 ∧ x.onlyAtGrantorsPremisesOrBusiness = true := by
  unfold classify shortUse; grind

def hire : Article "CA:6006.3" :=
  ⟨checked (fun _ => true) security (fun x => if shortUse x then .shortPrivilege else .lease)
       (fun _ => .saleFromInception) classify (fun _ _ => rfl)⟩

structure Truck where
  registrableMotorTruck : Bool
  manufacturerWeightPounds : Nat
  principallyRentalBusinessOneWayOrLocalIndividualPersonalProperty : Bool
  days : Nat
  identifiedAsRequiredByBoard : Bool
  leasedToCustomer : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

def oneWay (x : Truck) :=
  x.registrableMotorTruck && x.manufacturerWeightPounds ≤ 24000 &&
    x.principallyRentalBusinessOneWayOrLocalIndividualPersonalProperty && x.days ≤ 31 &&
    x.identifiedAsRequiredByBoard

def rentalTruck : Article "CA:6024" :=
  ⟨direct oneWay (fun x => (true,x.leasedToCustomer))⟩ -- notify designation AND any rental tax

inductive TransportEquipment where
  | train | bus | truck (facts : Truck) | tractorTrailer | dollyBogieChassis
  | cargoContainer | aircraftShip | passengerVehicle465 | passengerTrailerOrBaggage
  | otherEstablished
  deriving Repr, DecidableEq, ToJson, FromJson

def mobile : TransportEquipment → Bool
  | .passengerVehicle465 | .passengerTrailerOrBaggage => false
  | .truck t => !oneWay t
  | _ => true

-- A component, including one that becomes such later, is tested
-- by the category of the equipment of which it forms a part.
def transportation : Article "CA:6023" :=
  ⟨direct (fun _ => true) (fun equipmentOrComponentOf => mobile equipmentOrComponentOf)⟩

inductive TypeOfGoods where
  | motionPicture | linen (essentialRecurringCleaning : Bool)
  | furnishings (withLivingQuarters : Bool)
  | transport (equipmentOrComponent : TransportEquipment) (forPeopleOrGoods : Bool)
  | mobilehome (soldNewBeforeJuly1980 subjectToLocalPropertyTax : Bool)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Predecessor where
  | other | transfer6006point5b | byWillOrSuccession
  deriving Repr, DecidableEq, ToJson, FromJson

structure Rental where
  goods : TypeOfGoods
  sameFormAtLessor : Bool
  lessorPaidSalesReimbursementOrUseBasedOnPurchase : Bool
  predecessor : Predecessor
  sameFormAtPredecessor : Bool
  predecessorPaidSalesReimbursementOrUseBasedOnPurchase : Bool
  privateVideoCassetteTapeDiscWithoutRights : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

def acquisitionTax (x : Rental) :=
  let prior := x.predecessor != .other
  (x.sameFormAtLessor || (prior && x.sameFormAtPredecessor)) &&
    (x.lessorPaidSalesReimbursementOrUseBasedOnPurchase ||
      (prior && x.predecessorPaidSalesReimbursementOrUseBasedOnPurchase))

def exceptType : TypeOfGoods → Bool
  | .linen r | .furnishings r => r
  | .transport e b => mobile e && b
  | .mobilehome old taxed => !old || taxed
  | _ => false

def exceptRent (r : Rental) :=
  exceptType r.goods || (!r.privateVideoCassetteTapeDiscWithoutRights &&
    (r.goods == .motionPicture || acquisitionTax r))

theorem private_video (r : Rental) (movie : r.goods = .motionPicture)
    (priv : r.privateVideoCassetteTapeDiscWithoutRights = true) : exceptRent r = false := by
  simp [exceptRent,exceptType,movie,priv]

inductive Event where
  | titleExchangeBarter
  | possession (boardFindsInLieu : Bool)
  | workForConsumerWithSuppliedMaterials (outsideCA certificates6091 : Bool)
  | clubOrFraternalProvision | foodDrink | titleRetainedForPrice
  | specialOrderOrPublication
  | lease (facts : Rental)
  deriving Repr, ToJson, FromJson

def general (purchase : Bool) : Event → Bool
  | .possession b => b
  | .workForConsumerWithSuppliedMaterials a b => !purchase || a || b
  | .clubOrFraternalProvision | .foodDrink => !purchase
  | _ => true

def exception : Event → Bool
  | .lease r => exceptRent r
  | _ => false

-- Alternative grounds (e.g. a transfer of title also involving
-- food) can establish inclusion even if one event does not.
structure Conveyance where
  tangibleForConsideration : Bool
  ground : Event

def base (purchase : Bool) (x : Conveyance) :=
  x.tangibleForConsideration && general purchase x.ground

def includesBy (purchase : Bool) (x : Conveyance) :=
  base purchase x && !exception x.ground

theorem both_tests (b : Bool) (x : Conveyance) :
    Rules.Clauses (base b x) (exception x.ground) false true false (includesBy b x) := by
  unfold Rules.Clauses includesBy; grind

theorem processing (out cert : Bool) :
    let e := Conveyance.mk true (.workForConsumerWithSuppliedMaterials out cert)
    includesBy false e = true ∧ includesBy true e = (out || cert) := by
  simp [includesBy,base,general,exception]

def transfer (b : Bool) := checked (base b) (fun x => exception x.ground)
  (fun _ => true) (fun _ => false) (includesBy b) (by intro x h; simp [includesBy,h])

def sale : Article "CA:6006" := ⟨transfer false⟩
def purchase : Article "CA:6010" := ⟨transfer true⟩

structure Period where
  possessionByLesseeOrDesignee : Bool
  duringTerm : Bool
  propertyHere : Bool
  deliveredElsewhere : Bool
  deriving Repr, ToJson, FromJson

def continuing (s : Period) := s.duringTerm && s.possessionByLesseeOrDesignee && s.propertyHere

theorem delivery_not_controlling (s : Period) :
    continuing {s with deliveredElsewhere := !s.deliveredElsewhere} = continuing s := rfl

inductive Character where
  | continuingSaleHere | continuingPurchaseForUseHere

def lessor : Article "CA:6006.1" := ⟨direct continuing (fun _ => Character.continuingSaleHere)⟩
def lessee : Article "CA:6010.1" := ⟨direct continuing (fun _ => Character.continuingPurchaseForUseHere)⟩

def rentalSalesExclusion (situatedHere subjectToUse : Bool) := !situatedHere || subjectToUse
def noSecondTax : Article "CA:6390" :=
  ⟨direct (fun _ => true) (fun s : Bool × Bool => rentalSalesExclusion s.1 s.2)⟩

structure Occasional where
  propertyHeldInPermitActivityHereOrIfHere : Bool
  seriesWouldRequirePermit : Bool
  inActivityAndTransfer : Option Transport.Transfer
  producerOfHaySellingOtherProperty : Bool
  seriesWouldRequirePermitWithoutHay : Bool

def isolated (x : Occasional) :=
  !x.propertyHeldInPermitActivityHereOrIfHere && !x.seriesWouldRequirePermit

def occasional (x : Occasional) :=
  isolated x || x.inActivityAndTransfer.any Transport.intact ||
    (x.producerOfHaySellingOtherProperty && !x.seriesWouldRequirePermitWithoutHay)

def occasionalSale : Article "CA:6006.5" := ⟨direct occasional (fun _ => true)⟩

def section6367 (a : Transport.Asset) (x : Occasional) := occasional x && !Transport.listed a

theorem keep_business_exemption (a : Transport.Asset) (s : Transport.Transfer) (x : Occasional)
    (k : Transport.qualifyingTransfer a s = true) :
    (section6367 a x || Transport.qualifyingTransfer a s) = true := by simp [k]

-- Result is entitlement under §6367 only; §6281 is unaffected.
def generalExemption : Article "CA:6367" :=
  ⟨checked (fun v : Transport.Asset × Occasional => occasional v.2) (fun v => Transport.listed v.1)
     (fun _ => true) (fun _ => false) (fun v => section6367 v.1 v.2)
     (by intro x h; simp [section6367,h])⟩

structure Election where
  originalPurchaseUnder6006point5a : Bool
  originalPurchaserOrTransfereeUnderB : Bool
  firstLeasingByThisPersonAfterEffective : Bool
  videoDisqualified : Bool
  originalPurchasePrice : Nat

def allowed (e : Election) :=
  e.originalPurchaseUnder6006point5a && e.originalPurchaserOrTransfereeUnderB &&
    e.firstLeasingByThisPersonAfterEffective && !e.videoDisqualified
def electPurchaseBasis : Article "CA:6094.1" := ⟨direct allowed (·.originalPurchasePrice)⟩

structure Example where
  day : California.Date
  location : California.Sales.Location
  contract : Contract
  rent : Rental
  period : Period
  lesseeSubjectToUseTax : Bool
  verifiedTangibleRentalPeriodNoSpecialRules : Bool
  deriving Repr, ToJson, FromJson

structure Outcome where
  form : Form
  taxableOnRent : Option California.Sales.Kind
  lessorCollects : Bool
  amountCents : Nat
  deriving Repr, DecidableEq, ToJson

def taxableAs (x : Example) : Option California.Sales.Kind :=
  if classify x.contract != .lease || !continuing x.period || exceptRent x.rent then none
  else if rentalSalesExclusion x.period.propertyHere x.lesseeSubjectToUseTax then some .taxableUse
  else some .retailSale

theorem lessee_liability (x : Example) (positive : taxableAs x = some .taxableUse) :
    x.lesseeSubjectToUseTax = true ∧ x.period.propertyHere = true ∧ exceptRent x.rent = false := by
  unfold taxableAs continuing rentalSalesExclusion at positive; grind

def calculate (x : Example) : Except String Outcome := do
  unless x.verifiedTangibleRentalPeriodNoSpecialRules && x.day.valid2025 &&
    x.contract.durationMinutes > 0 && !x.contract.chargesCentsForOneAgreement.isEmpty do
    throw "Review lease, period, location and base"
  let c := classify x.contract
  if c == .saleFromInception then throw "Price and situs at inception are required for a security sale"
  let some k := taxableAs x | return ⟨c,none,false,0⟩
  let r ← California.Sales.compute ⟨x.day,x.location,k,x.contract.chargesCentsForOneAgreement.sum,.ordinary,0⟩
  return ⟨c,some k,k == .taxableUse,r.netCents⟩

-- CDTFA Reg. 1660(e) tool rental example (C). The last charge
-- is $5 in the published example. Location/rate are illustrative.
def tools (sprayer : Nat) : Example :=
  ⟨⟨2025,8,1⟩,.verifiedCity "Los Angeles" "Los Angeles",
    ⟨[400,400,400,400,sprayer],480,true,true,false,false⟩,
    ⟨.other,true,false,.other,false,false,false⟩,⟨true,true,true,false⟩,true,true⟩

set_option maxRecDepth 100000
theorem one_agreement :
    ((calculate (tools 500)).toOption.map (·.amountCents)) = some 205 ∧
    ((calculate (tools 400)).toOption.map (·.amountCents)) = some 195 ∧
    ((calculate (tools 399)).toOption.map (·.amountCents)) = some 0 := by decide +kernel

end TaxLaw.Leases
