import TaxLaw.ParcelFlow
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Title (EntityCase EntityBill Asset Takeover Solar Report)
deriving instance Repr, ToJson, FromJson for Title.Affiliation

inductive Holdings where
 | acquisition (portfolio : EntityCase)
 | related (group : Title.Affiliation)
 | cooperative (exceptionUnder61i : Bool)
 | questionnaire (entityWithin64e hasCaliforniaRealty hasEitherAboveHalfChange : Bool)
 | energy (flip : Solar) (otherAsset : Bool)
 | request (filing : Title.Filing)
 deriving Repr, ToJson, FromJson

inductive TitleOrder where
 | noDutyFromEvent
 | reviewOtherRealProperty
 | portfolio (v : EntityBill)
 | reportToState (party : Report) (nominalDue : Date) (filedValidlyWithin90 : Bool)
 | affiliation (substantivelyCovered satisfiesProofRequirement : Bool)
 | cooperativeException (under61i : Bool)
 | ftbMustAsk (ask transmitNamesAndAddresses : Bool)
 | disregardControlForSystemOnly
 deriving Repr, ToJson, DecidableEq

def addressedTo (k : String) :=
  if k=="480.1" then Report.acquirer480_1
  else if k=="480.2" then .entity480_2 else .none

def reportingTime (k : String) (s : Title.Filing) : Option (Resolution TitleOrder) := do
  guard (addressedTo k  !=  .none)
  guard ((s.change.toList ++ s.writtenBOERequest.toList ++ s.effectivelyFiled.toList).all Date.valid)
  let some t := Title.clock s | return .onlyWhen false .noDutyFromEvent .noDutyFromEvent
  return .onlyWhen true .noDutyFromEvent (.reportToState (addressedTo k)
                     (California.Statute.plusDays 90 t) (Title.within90 s))

def takeovers : String → Holdings → Option (Resolution TitleOrder)
 | k, .acquisition x => do
    let a ← (Title.evaluate x).toOption
    if k=="64" then return .onlyWhen true .noDutyFromEvent (.portfolio a)
    if k=="64.1" then
       return .onlyWhen (x.parcels.any fun p => p.solar.isSome) .reviewOtherRealProperty (.portfolio a)
    guard (addressedTo k  !=  .none)
    if a.reportingPartyForChange  !=  addressedTo k then
      -- A separate written request has its own addressee. Present that
      -- letter through the request case when this event concerns another party.
      guard x.writtenRequest.isNone
      return .onlyWhen false .noDutyFromEvent .noDutyFromEvent
    reportingTime k (Title.requiredFiling x)
 | "64", .related g =>
    some (.onlyWhen (Title.sanctioned g) (.affiliation false false)
                   (.affiliation true g.proofUnderPerjuryToAssessor))
 | "64", .cooperative yes => some (.onlyWhen yes (.cooperativeException false) (.cooperativeException true))
 | "64", .questionnaire ask own change =>
    some (.onlyWhen ask (.ftbMustAsk false false) (.ftbMustAsk true (own && change)))
 | "64.1", .energy x separate =>
    some ⟨!separate,Title.flipped x,.reviewOtherRealProperty,.reviewOtherRealProperty,
           .disregardControlForSystemOnly⟩
 | k, .request s => reportingTime k s
 | _,_ => none

def controlCase (purchaserAlreadyHeld excluded late : Bool) : Holdings :=
  .acquisition (Title.sampleControl true purchaserAlreadyHeld excluded late)

def flipPortfolio (second : Bool) : Holdings :=
  let x := Title.sampleControl true true false false
  let project : Solar := ⟨true,true,true,true,true,true,true,true,true,second⟩
  let tx := {x.transfer with
     cohortInitial62a2Transfer:=none,
     previousCountableFromOriginals:=⟨0,0⟩,thisTransferFromOriginals:=⟨0,0⟩}
  .acquisition {x with transfer:=tx, parcels:=[
     ⟨false,some project,300000,900000⟩,⟨false,none,200000,600000⟩]}

def assetFlags (second : Bool) := (resolve (takeovers "64.1") (flipPortfolio second)).bind fun
  | .portfolio bill => some (bill.parcels.map Title.ParcelResult.reset,bill.annualBasicCents)
  | _ => none

theorem solar_and_non_solar :
    assetFlags false = some ([false,true],900000) ∧
    assetFlags true = some ([true,true],1500000) := by decide +kernel

theorem asset_specific (p : Takeover) (a : Asset) (controlled : Title.control p)
    (clear : p.establishedExclusion = .none) (noOriginal : Title.originals p = false) :
    (Title.reassess p a).reset = !(a.solar.any Title.flipped) := by
  simp [Title.reassess,Title.resets,controlled,clear,noOriginal]

set_option maxRecDepth 20000 in
theorem original_or_new_holder :
    resolve (takeovers "480.1") (controlCase true true false)=
        some (.reportToState .acquirer480_1 ⟨2025,9,29⟩ true) ∧
    resolve (takeovers "480.2") (controlCase true false false)=some .noDutyFromEvent ∧
    resolve (takeovers "480.2") (controlCase false false true)=
        some (.reportToState .entity480_2 ⟨2025,9,29⟩ false) := by decide +kernel

theorem takeover_and_duties (k : String) (x : Holdings) (v : TitleOrder) :
    resolve (takeovers k) x=some v ↔ permits (takeovers k) x v :=
  prescribed_effect (takeovers k) x v
end TaxLaw.RealEstateLaw
