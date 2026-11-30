import TaxLaw.BaseTransfers
import TaxLaw.Title
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Replacement (Before19 Legacy Dwelling Inspector Rescind Potential)
open California (Date)
deriving instance Repr, ToJson, FromJson for Inspector, Before19, Potential, Dwelling, Legacy, Rescind
deriving instance Repr, ToJson, FromJson for Title.Displacement

inductive OldRoll where
  | inheritance (q : Before19)
  | claimCosts (f : Potential) (who : Inspector)
  | relocate (q : Legacy)
  | reverse (x : Rescind)
  | displaced (q : Title.Displacement)
  deriving Repr, FromJson, ToJson

inductive ProtectedRoll where
  | outside | referToProp19
  | oldFamily (award : Realty.Award) (amountOfPriorValueProtected : Nat)
  | notice (maySendSecond : Bool) (costCeiling amountRetained : Nat) (mayInspect : Bool)
  | move (award : Realty.Award) (effectiveStamp : Nat) (transferredBeforeLaterAdjustments : Option Nat)
  | rescission (allowed : Bool) (escapePeriodBegins : Option Date)
  | publicDisplacement (effective : Date) (baseCents : Nat)
      (assessSupplementallyUsing68 lastFourFiscalYearsOnly : Bool)
  deriving Repr, DecidableEq, ToJson

def baseRelief : String → OldRoll → Option (Resolution ProtectedRoll)
 | "63.1", .inheritance q => do
     guard (q.transferred.valid && q.claim.claimDate.valid && q.transferred.stamp≤q.claim.claimDate.stamp)
     let transferred := q.transferred.stamp
     return ⟨transferred≥19861106,transferred≥20210216,.outside,
       .oldFamily (Replacement.oldAward q) (Replacement.protectedOld q),.referToProp19⟩
 | "63.1", .claimCosts f who => do
     let (maySend,charge,kept,inspect) := Replacement.admin f who
     return .onlyWhen true .outside (.notice maySend charge kept inspect)
 | "69.5", .relocate q => do
     let m := q.x.move
     let effective := max m.sold.stamp m.acquired.stamp
     guard (m.sold.valid && m.acquired.valid && m.filed.valid && effective ≤ m.filed.stamp)
     let award := Replacement.oldRelief q
     let amount := if award == .unavailable then none else some m.originalAdjustedBase
     return ⟨true, Replacement.prop19Move m, .outside, .move award effective amount, .referToProp19⟩
 | "69.5", .reverse x => do
     guard (x.granted.valid && x.delivered.valid && x.granted.stamp≤x.delivered.stamp)
     return .onlyWhen true .outside (.rescission (Replacement.rescind x) (Replacement.escapeFrom x))
 | "68", .displaced p => do
     guard ([p.triggeringEvent,p.assessment,p.newAcquisition,p.requestDate,p.fourYearStart].all Date.valid)
     let deadline := ISO.afterMonths p.fourYearStart 48
     guard (deadline.valid && p.newAcquisition.stamp≤p.requestDate.stamp)
     let trigger := p.coveredDisplacementInCA && p.comparable &&
                    p.triggeringEvent.stamp>19750301 && p.assessment.stamp>19820608
     let effective := ISO.afterMonths {p.newAcquisition with day:=1} 1
     let roll := ProtectedRoll.publicDisplacement effective (20*Title.substituted p) true
     return ⟨trigger,p.requestDate.stamp>deadline.stamp,.outside,roll false,roll true⟩
 | _,_ => none

theorem displacement_market_cap (p : Title.Displacement) :
   20*Title.substituted p ≤ 100*p.newMarket := by unfold Title.substituted; omega

def legacyChild (day : Nat) : OldRoll :=
  let d : Date := ⟨2021,2,day⟩
  let c : Realty.Claim := ⟨true,.parentChild (.born false),.familyFarm true,⟨2021,3,4⟩,none,none,none⟩
  .inheritance ⟨d,d,c,true,false,false,2021,false,false,false,910000,0,250000,250000,false⟩

def countyMove (old : Bool) : OldRoll :=
  let m : Realty.Move :=
    ⟨⟨2020,12,1⟩,if old then ⟨2021,3,31⟩ else ⟨2021,4,1⟩,⟨2021,5,1⟩,
     true,true,true,⟨2020,12,1⟩,true,55,false,none,0,120000,400000,420000⟩
  .relocate ⟨⟨m,true,true,false,false,true,.party⟩,false,0,false,false,false,
    false,true,none,false,false,false,false,false,true,false⟩

def takenHome (day price : Nat) : OldRoll :=
 .displaced ⟨true,⟨2021,1,7⟩,⟨2025,1,1⟩,true,⟨2023,12,31⟩,⟨2025,1,day⟩,
              ⟨2021,1,7⟩,160000,600000,price,price⟩

theorem two_prop19_dates :
  resolve (baseRelief "63.1") (legacyChild 15)=some (.oldFamily .retroactive 90000) ∧
  resolve (baseRelief "63.1") (legacyChild 16)=some .referToProp19 ∧
  resolve (baseRelief "69.5") (countyMove true)=some (.move .retroactive 20210331 (some 120000)) ∧
  resolve (baseRelief "69.5") (countyMove false)=some .referToProp19 := by decide +kernel

theorem statutory_taking :
  resolve (baseRelief "68") (takenHome 7 720000)=
    some (.publicDisplacement ⟨2024,1,1⟩ 16000000 true false) ∧
  resolve (baseRelief "68") (takenHome 8 770000)=
    some (.publicDisplacement ⟨2024,1,1⟩ 21000000 true true) := by decide +kernel

theorem available_relief (k : String) (x : OldRoll) (v : ProtectedRoll) :
    resolve (baseRelief k) x=some v ↔ permits (baseRelief k) x v :=
  prescribed_effect (baseRelief k) x v
end TaxLaw.RealEstateLaw
