import TaxLaw.MarketEntries
import TaxLaw.BillAndNoteMaturity
import TaxLaw.CorporateExcise
import TaxLaw.Redetermination

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure BearerBond where
  issued : California.Date
  maturity : California.Date
  principal : Nat
  naturalIssuer : Bool := false
  publicInstrument : Bool := true
  avoidanceRule : Bool := false
  registered : Bool := false
  registration149 : Bool := false
  saleRestricted : Bool := false
  outsideInterest : Bool := false
  faceStatement : Bool := false
  holderGain : Int := 0
  deriving Repr, ToJson, FromJson

def registration163 (x : BearerBond) : Interest.Registration :=
  ⟨x.naturalIssuer,x.publicInstrument,(Procedure.months x.issued 12).stamp < x.maturity.stamp,
    x.avoidanceRule,x.registered⟩
def offshoreBearer (x : BearerBond) := x.saleRestricted && x.outsideInterest && x.faceStatement
def subjectIssue (x : BearerBond) := Interest.formBar (registration163 x) &&
  !x.registration149 && !offshoreBearer x
structure BearerLiability where
  subjectIssuer : Bool
  issuerCents : Nat
  holderOrdinaryBy1287 : Nat
  deriving Repr, DecidableEq, ToJson

def bearerCharges (x : BearerBond) : Option BearerLiability := do
  guard (x.issued.valid && x.maturity.valid && x.issued.stamp ≤ x.maturity.stamp)
  let b := subjectIssue x
  let s : SourceReading.Subject (Bool × Nat × California.Date × California.Date) :=
    ⟨some true,(b,x.principal,x.issued,x.maturity)⟩
  let result : SourceReading.Decision Nat := SpecialExcise.issueFee.rule.run s
  let cents := match result with | .effect n => n | _ => 0
  return ⟨b,cents,bearerGain ⟨registration163 x,b,x.holderGain⟩⟩

def unregisteredIssueRows (x : BearerBond) : TradeRows :=
  let v := bearerCharges x
  let taxed := v.any (·.subjectIssuer)
  let req := Interest.needsRegistration (registration163 x)

  [[ratioIf taxed ((v.map (·.issuerCents)).getD 0 : Nat) 100, checkIf v.isNone "Issue through maturity"],
   [ratioIf taxed x.principal 100],
   [countIf taxed (x.maturity.year+1-x.issued.year)],
   [traceIf req "Registration required by 163(f)"],
   [traceIf req "Registration required by 163(f)"],
   [valueIf x.registration149 0],
   [valueIf (offshoreBearer x) 0],
   [valueIf (offshoreBearer x) 0],
   [traceIf x.saleRestricted "Non-US sales restrictions"],
   [traceIf x.outsideInterest "Interest outside US and possessions"],
   [traceIf x.faceStatement "Face limitation"],
   [valueIf x.registered 0]]

def bondDays (extra : Nat) : BearerBond :=
  {issued := ⟨2025,12,31⟩, maturity := California.Statute.plusDays extra ⟨2026,12,31⟩,
   principal := 100000, holderGain := 1000}
theorem one_more_day_counts_three_calendar_years :
    bearerCharges (bondDays 0) = some ⟨false,0,0⟩ ∧
    bearerCharges (bondDays 1) = some ⟨true,300000,0⟩ ∧
    bearerCharges {bondDays 1 with saleRestricted := true, outsideInterest := true, faceStatement := true} =
      some ⟨false,0,1000⟩ := by decide +kernel

def registeredIssuerCalcRule (k : String) (x : BearerBond) : Option (Resolution BearerLiability) := do
  guard (["US:4701"].contains k)
  let r ← bearerCharges x
  return .onlyWhen true r r

theorem registeredIssuerCalc_exact (k : String) (x : BearerBond) (r : BearerLiability) :
    resolve (registeredIssuerCalcRule k) x = some r ↔ permits (registeredIssuerCalcRule k) x r :=
  prescribed_effect _ _ _

inductive BondChargeQuestion where
  | unregisteredIssue (facts : BearerBond)
  deriving Repr, ToJson, FromJson

def registeredIssuerPlan : BondChargeQuestion → Plan TradeEffect
  | .unregisteredIssue x => ⟨"US:4701",unregisteredIssueRows x⟩

abbrev registeredIssuerRule := readPlan registeredIssuerPlan
theorem registeredIssuer_cases (k : String) (x : BondChargeQuestion) (v : Judgments TradeEffect) :
    resolve (registeredIssuerRule k) x = some v ↔ permits (registeredIssuerRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
