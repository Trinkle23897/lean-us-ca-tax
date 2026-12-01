import TaxLaw.CheckCorporatePredecessor
import TaxLaw.CheckCorporateRetailSitus

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

structure Shipped where
  property : Goods
  toStateByPurchaser : Bool
  deriving Repr, ToJson, FromJson

inductive Carriage where
  | presumePurchaseFromRetailerForStateConsumptionOnOrAfter (since : Date)
  deriving Repr, ToJson, DecidableEq

def shipped (x : Shipped) : Outcome Carriage :=
  assess (tpp x.property && x.toStateByPurchaser) false
    (.presumePurchaseFromRetailerForStateConsumptionOnOrAfter ⟨1935,7,1⟩)

def ImportPresumption (x : Shipped) :=
  Determination (x.toStateByPurchaser ∧ Physical x.property) False
    (fun v => v = Carriage.presumePurchaseFromRetailerForStateConsumptionOnOrAfter ⟨1935,7,1⟩)

theorem carried_or_shipped (q : Shipped) (y : Outcome Carriage) :
    shipped q = y ↔ ImportPresumption q y :=
  determines (by simp [fixtures_and_lines,and_comm]) (by simp) (by intro v; exact eq_comm) y

def imports := rule ImportPresumption shipped carried_or_shipped ⟨volume,true⟩

def outside2025 := "CA:6247@RTC6247.19531656"
def outsideSB1406 := "CA:6247@RTC6247.202610361"

inductive Signer where
  | purchaser | authorizedRepresentative | another | unsigned
  deriving Repr, ToJson, FromJson, DecidableEq

structure Delivered where
  day : Date
  goods : Goods
  deliveredOutside : Bool
  residentUnder2025Law : Bool
  retailerKnewResident : Bool
  writtenStatementOfPurchaseForDesignatedNonstatePoints : Bool
  signedBy : Signer
  vendorRetainedStatement : Bool
  boardSatisfiedWithOtherEvidenceOfNonstatePurpose : Bool
  deriving Repr, ToJson, FromJson

inductive ExternalDelivery where
  | noSuchPresumption
  | boughtFromRetailerForAndConsumedInCalifornia
  | controverted
  deriving Repr, ToJson, DecidableEq

def eligibleDelivery (t : Delivered) :=
  tpp t.goods && t.deliveredOutside && t.residentUnder2025Law && t.retailerKnewResident
def controverts (t : Delivered) :=
  (t.writtenStatementOfPurchaseForDesignatedNonstatePoints && t.vendorRetainedStatement &&
   (t.signedBy == .purchaser || t.signedBy == .authorizedRepresentative)) ||
   t.boardSatisfiedWithOtherEvidenceOfNonstatePurpose

def delivery2025 (t : Delivered) : ExternalDelivery :=
  if !eligibleDelivery t then .noSuchPresumption
  else if controverts t then .controverted else .boughtFromRetailerForAndConsumedInCalifornia

def ResidentOutside (t : Delivered) :=
  t.residentUnder2025Law ∧ t.retailerKnewResident ∧ t.deliveredOutside ∧ Physical t.goods

def Contrary (t : Delivered) :=
  t.boardSatisfiedWithOtherEvidenceOfNonstatePurpose ∨
    (t.vendorRetainedStatement ∧ t.writtenStatementOfPurchaseForDesignatedNonstatePoints ∧
       t.signedBy ∈ [Signer.purchaser,.authorizedRepresentative])

def PresumedUse (t : Delivered) : ExternalDelivery → Prop
  | .noSuchPresumption => ¬ResidentOutside t
  | .boughtFromRetailerForAndConsumedInCalifornia => ResidentOutside t ∧ ¬Contrary t
  | .controverted => Contrary t ∧ ResidentOutside t

def deliveryByVersion (x : Delivered) := underText outside2025 outsideSB1406 x.day (delivery2025 x)
def DeliveredOutside (x : Delivered) :=
  VersionOf (outside2025 = ·) outsideSB1406 x.day (PresumedUse x)

theorem vendor_knowledge_and_evidence (q : Delivered) (y : Outcome (Enactment ExternalDelivery)) :
    deliveryByVersion q = y ↔ DeliveredOutside q y := by
  apply edition (by simp)
  intro v
  have atSale : eligibleDelivery q ↔ ResidentOutside q := by
    simp [eligibleDelivery,ResidentOutside,fixtures_and_lines]
    grind
  have evidence : controverts q ↔ Contrary q := by
    simp [controverts,Contrary]
    grind
  cases v <;> simp [delivery2025,PresumedUse,←atSale,←evidence] <;> grind

def knownDelivery : Delivered := ⟨⟨2025,7,10⟩,volume,true,true,true,true,.authorizedRepresentative,true,false⟩
def outsideState := rule DeliveredOutside deliveryByVersion vendor_knowledge_and_evidence knownDelivery

theorem retain_the_signed_statement :
     delivery2025 knownDelivery = .controverted ∧
     delivery2025 {knownDelivery with vendorRetainedStatement := false} =
       .boughtFromRetailerForAndConsumedInCalifornia ∧
     delivery2025 {knownDelivery with retailerKnewResident := false} = .noSuchPresumption := by
  decide +kernel

end TaxLaw.CheckCorporate
