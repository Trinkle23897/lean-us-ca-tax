import TaxLaw.PastOwner
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Weather (Resident Postpone)

inductive OldDisaster where
 | claim (r : Resident)
 | supplemental (r : Resident) (ordinanceUnpaidNondelinquent1989_90 : Bool)
                (correctedSent originalFirstDelinquency : Date)
 | postponement (eligibleAndAdopted secured : Bool) (fiscalStart : Nat) (installment : Date)
 deriving Repr, ToJson, FromJson

inductive ReliefYears where
 | elsewhere
 | stormOrQuakeCountyAndProperty (county property : Bool)
 | originalSecured (installment : Nat) (r : Postpone)
 | revisedSupplementalDate (d : Date)
 | extendedWithoutStatePayment (d : Date)
 deriving Repr, ToJson, DecidableEq

def special1990 (a b : Bool) (year : Nat) (d : Date) :=
   a && b && ((year==1989 && d.stamp==19900410) || (year==1988 && d.stamp==19891210))

def affectedYear : String → OldDisaster → Option (Resolution ReliefYears)
 | k,.claim s => do
    guard (["181","185","197","197.1"].contains k)
    let quake := ["197","197.1"].contains k
    let covered := if quake then s.event == .quake1989 else s.event == .feb1986
    if !covered then return .onlyWhen false .elsewhere .elsewhere
    let d ← (Weather.original s).toOption
    let answer := if k=="181" || k=="197"
        then ReliefYears.stormOrQuakeCountyAndProperty s.governorAnd170OrdinanceForEvent d.chapterProperty
        else .originalSecured (if quake then 1 else 2) d
    return .onlyWhen true .elsewhere answer
 | "197.9",.supplemental s county sent first => do
    guard (sent.valid && first.valid && sent.stamp≥s.assessorReceivedClaim.stamp)
    let _ ← (Weather.original s).toOption
    return .onlyWhen (county && Weather.applicablePast true s) .elsewhere
           (.revisedSupplementalDate (Parcel.later (Procedure.monthEndAfter sent 1) first))
 | "198.1",.postponement a b year due => do
    guard due.valid
    return .onlyWhen (special1990 a b year due) .elsewhere (.extendedWithoutStatePayment ⟨1990,12,10⟩)
 | _,_ => none

theorem no_new_disaster_deferral (r : Resident) (late : 19891210 < r.assessorReceivedClaim.stamp)
   (quake : Bool) : Weather.regularPast quake r = false := by
  simp [Weather.regularPast,Weather.not_reopened r late quake]

theorem exactly_two_installments (a b : Bool) (y : Nat) (d : Date) :
    special1990 a b y d ↔ a ∧ b ∧
        ((y=1989 ∧ d.stamp=19900410) ∨ (y=1988 ∧ d.stamp=19891210)) := by
  simp [special1990,and_assoc]

def flood86 (loss : Nat) : OldDisaster :=
  .claim ⟨.feb1986,true,true,true,125000,loss,⟨1983,6,20⟩,true,false,⟨1986,4,10⟩,false,
          some ⟨1986,5,15⟩,some ⟨1986,5,20⟩⟩

def quake89 (eligibleHome : Bool) (loss : Nat) : OldDisaster :=
  .claim {Weather.quakeHouse loss with qualifyingMarchFirst := eligibleHome}

theorem home_and_other_property :
    resolve (affectedYear "197") (quake89 true 5000) = some (.stormOrQuakeCountyAndProperty true true) ∧
    resolve (affectedYear "197") (quake89 false 5000) = some (.stormOrQuakeCountyAndProperty true false) ∧
    resolve (affectedYear "197") (quake89 false 24000) = some (.stormOrQuakeCountyAndProperty true true) :=
     by decide +kernel

theorem past_deferral (k : String) (x : OldDisaster) (v : ReliefYears) :
    resolve (affectedYear k) x=some v ↔ permits (affectedYear k) x v :=
  prescribed_effect (affectedYear k) x v
end TaxLaw.RealEstateLaw
