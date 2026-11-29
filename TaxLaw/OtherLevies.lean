import TaxLaw.ClosingMeasure
namespace TaxLaw.EnterpriseLaw
open Lean
open Franchise (Charge)
deriving instance Repr,ToJson,FromJson for Charge
structure OtherLevy where
   kind : Kind
   yearBegins : Nat
   subjectToApplicableTaxUnderThisPart : Bool
   charge : Charge
   deriving Repr,ToJson,FromJson
def Retained (k : Charge) :=
    k = .specialFranchiseRealty ∨ k = .realProperty ∨ k = .localUtilityUser ∨ k = .salesOrUse ∨
    k = .stateEnergy ∨ k = .stateEmergencyPhone ∨ k = .vehicleRegistration ∨ k = .stateVehicleOrOperation
theorem enumerated (k : Charge) : Franchise.remains k ↔ Retained k := by
   cases k <;> simp [Franchise.remains,Retained]
def changesOperative (x : OtherLevy) :=
    decide (x.yearBegins ≥ if x.charge = .salesOrUse then 1980 else 1981)
def replaced (x : OtherLevy) : Option Bool :=
   if changesOperative x then some (x.subjectToApplicableTaxUnderThisPart &&
      classify x.kind != .operating && !Franchise.remains x.charge) else none
def InLieu (x : OtherLevy) (v : Bool) :=
    changesOperative x ∧ (v ↔ x.subjectToApplicableTaxUnderThisPart ∧
     (IsIndustry x.kind .bank ∨ IsIndustry x.kind .financing) ∧ ¬Retained x.charge)
theorem banks_and_financial (x : OtherLevy) (v : Bool) :
    replaced x = some v ↔ InLieu x v := by
   simp only [InLieu,←classified_as,←enumerated,replaced]
   cases classify x.kind <;> cases v <;> simp <;> grind
structure FranchiseAsset where
   corporationTaxableCh2 : Bool
   subject : Charge
   specialFranchiseOwnedHeldOrUsed : Bool
   otherwiseExempt : Bool
   productiveActualRealtyAlone : Nat
   intangibleRightsValue : Nat
   deriving Repr,ToJson,FromJson
inductive Interest where
   | levySupplanted
   | assessAnnuallyByBoardAsXIII19MayAssumeNecessaryIntangibles (basis : Nat)
   | noChangeHere
   deriving Repr,ToJson,DecidableEq
def substitution (x : FranchiseAsset) : Interest :=
   if !x.corporationTaxableCh2 then .noChangeHere
   else if x.subject == .generalFranchiseAdValorem then .levySupplanted
   else if x.subject == .specialFranchiseRealty && x.specialFranchiseOwnedHeldOrUsed && !x.otherwiseExempt
   then .assessAnnuallyByBoardAsXIII19MayAssumeNecessaryIntangibles x.productiveActualRealtyAlone
   else .noChangeHere
def AssetsCharged (x : FranchiseAsset) (s : Interest) :=
   let replacedTax := x.corporationTaxableCh2 ∧ x.subject = .generalFranchiseAdValorem
   let assessable := x.corporationTaxableCh2 ∧ x.subject = .specialFranchiseRealty ∧
                         x.specialFranchiseOwnedHeldOrUsed ∧ ¬x.otherwiseExempt
   (replacedTax ∧ s = .levySupplanted) ∨
    (assessable ∧ s = .assessAnnuallyByBoardAsXIII19MayAssumeNecessaryIntangibles x.productiveActualRealtyAlone) ∨
     (¬replacedTax ∧ ¬assessable ∧ s = .noChangeHere)
theorem interest_retained (x : FranchiseAsset) (r : Interest) :
    some (substitution x) = some r ↔ AssetsCharged x r := by
   unfold AssetsCharged substitution;grind
theorem cannot_add_intangibles (x : FranchiseAsset) (n : Nat) :
    substitution {x with intangibleRightsValue := n} = substitution x := rfl
structure Receipt where
   description : String
   assessedValue : Nat
   rateNumerator : Nat
   rateDenominator : Nat
   paid : Nat
   first : California.Date
   last : California.Date
   deriving Repr,ToJson,FromJson,DecidableEq
structure Demand where
   requestByCh2Taxpayer : Bool
   localCollectorPaidPropertyTax : Bool
   details : Receipt
   deriving Repr,ToJson,FromJson
def officialReceipt (x : Demand) : Option Receipt :=
   if x.requestByCh2Taxpayer && x.localCollectorPaidPropertyTax then some x.details else none
theorem must_give_receipt (x : Demand) (v : Option Receipt) :
   some (officialReceipt x) = some v ↔
     ((x.requestByCh2Taxpayer ∧ x.localCollectorPaidPropertyTax ∧ v = some x.details) ∨
     ((¬x.requestByCh2Taxpayer ∨ ¬x.localCollectorPaidPropertyTax) ∧ v = none)) := by
   unfold officialReceipt;grind
end TaxLaw.EnterpriseLaw
