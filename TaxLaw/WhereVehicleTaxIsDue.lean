import TaxLaw.TransportExclusions
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Transport Registration

structure TaxableUse where
 property : Transport.Asset
 firstCoveredUseInCalifornia : Option California.Date
 deriving Repr, ToJson, FromJson

def payableNow (x : TaxableUse) : Option (Nat × Penalties) := do
 let d ← x.firstCoveredUseInCalifornia
 if d.valid && Transport.listed x.property then return (d.stamp,regime x.property)
 else none

theorem first_use_controls (x : TaxableUse) (v : Option (Nat × Penalties)) :
 some (payableNow x) = some v ↔
   (∀ d, x.firstCoveredUseInCalifornia = some d → d.valid → listed x.property →
     v = some (d.stamp,if Transport.registered x.property then .section6292
                       else if identified x.property || trailer x.property then .section6293 else .asIf6451)) ∧
   (¬(x.firstCoveredUseInCalifornia.any California.Date.valid && listed x.property) → v=none) := by
 cases h : x.firstCoveredUseInCalifornia <;> simp [payableNow,h,regime] <;> grind

structure Filing where
 trans : Transaction
 form : Application
 deriving Repr, ToJson, FromJson

def registrationRoute (c : Chapter) (x : Filing) : Option Purchaser :=
 if trigger x.trans c then some (payable (x.trans,x.form)) else none

theorem direct_payment (c : Chapter) (x : Filing) (v : Option Purchaser) :
 some (registrationRoute c x) = some v ↔
 (if trigger x.trans c then
     v = some ⟨office x.trans.asset,false,x.form.submittedStamp.isSome,
       ⟨x.form.submittedStamp.isSome && x.form.lateAndSubjectToRegistrationPenalty,x.form.unpaidWhenRequired⟩⟩
  else v=none) := by
 simp [registrationRoute,payable,defaults];grind

theorem dealer_remits (s : Submission) (v : Route) :
 some (route s) = some v ↔
    ((¬covered s ∨ (covered s ∧ ¬irregular s ∧ exempted s)) ∧ v = .ordinaryRemittance) ∨
     (covered s ∧ irregular s ∧ v = .review) ∨
     (covered s ∧ ¬irregular s ∧ ¬exempted s ∧
      v = .dmv ⟨s.salesTax + s.districtUseTax,
       if s.reportingBegan ≥ 20210101 then s.filing.submittedStamp else none,true,defaults s.filing⟩) := by
 simp [route,obligation];grind

def unpaid (a : Transport.Asset) (paid : Bool) : Filing :=
 ⟨{privateVehicle with asset:=a},⟨some 20251014,true,if paid then 0 else 72300,false⟩⟩

inductive RegistrationCertificateFor where
 | vehicle6272 | coach18001point8 | mobile18008 | other
 deriving Repr, ToJson, FromJson, DecidableEq

structure Clearance where
 property : RegistrationCertificateFor
 boardProvidesForIssuance : Bool
 fromBoardOrRetailerOfListedItems : Bool
 properFormAndAllBoardConditions : Bool
 issuedAlteredForgedOrUsedContraryToRequirements : Bool
 deriving Repr, ToJson, FromJson

def clearanceOffice : RegistrationCertificateFor → Option Destination
 | .vehicle6272 => some .motorVehicles
 | .coach18001point8 | .mobile18008 => some .housing
 | .other => none

def certificateValid (x : Clearance) :=
 x.boardProvidesForIssuance && x.fromBoardOrRetailerOfListedItems && x.properFormAndAllBoardConditions

/-- A valid certificate permits registration. A separate misdemeanor
finding concerns contrary conduct with respect to a covered certificate. -/
def clearTitle (x : Clearance) : Option Destination × Bool :=
 (if certificateValid x then clearanceOffice x.property else none,
  (clearanceOffice x.property).isSome && x.issuedAlteredForgedOrUsedContraryToRequirements)

theorem clearance_and_offense (x : Clearance) (v : Option Destination × Bool) :
 some (clearTitle x) = some v ↔
    v.1 = (if x.boardProvidesForIssuance ∧ x.fromBoardOrRetailerOfListedItems ∧
             x.properFormAndAllBoardConditions then clearanceOffice x.property else none) ∧
    (v.2 ↔ x.property ≠ .other ∧ x.issuedAlteredForgedOrUsedContraryToRequirements) := by
 cases v
 cases h : x.property <;> simp [clearTitle,certificateValid,h,clearanceOffice] <;> grind
end TaxLaw.RetailTransactionsLaw
