import TaxLaw.MarketEntries
import TaxLaw.HomeTransfer
import TaxLaw.TransferInstruments
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive TransferReorganization where
  | bankruptcy | railroadEquity | corporateEquity | identityOnly
  deriving Repr, DecidableEq, ToJson, FromJson

def groundForDeed : LocalLevies.Ground → Nat
  | .reorganization .. => 23
  | .sec .. => 24
  | .partnerInterest .. | .titleOnly .. => 25
  | .marital .. => 27
  | .tribalReturn .. => 30
  | _ => 0

structure DocumentTransfer where
  reorganization : Option TransferReorganization := none
  confirmed : Option California.Date := none
  unincorporated : Bool := false
  partnership : Bool := false
  continued : Bool := false
  retains : Bool := false
  ownerProportionsAndOnlyTitle : Bool := false
  termination : Bool := false
  alreadyLevied : Bool := false
  secRecital : Bool := false
  secSpecific : Bool := false
  secObedience : Bool := false
  spousalProperty : Bool := false
  requiredDivision : Bool := false
  signedRecital : Bool := false
  tribalGranteeFeeSimple : Bool := false
  excludesCommerce : Bool := false
  listedUsesOnly : Bool := false
  administrativeAppeal : Bool := false
  valueDetermined : Bool := false
  deed : Option LocalLevies.Deed := none
  closing : Option LocalLevies.HomeClosing := none
  deriving Repr, FromJson, ToJson

structure LocalTransferResult where
  date : Option California.Date
  levy : Option LocalLevies.Bill
  timely : Bool
  grounds : List Nat
  locality : Option Nat
  partnerBasis : Option Nat
  houseCosts : Option (Nat × Nat)
  taxes : Option (Int × Int)
  deriving Repr, DecidableEq, ToJson

def levyDocumentTax (x : DocumentTransfer) : LocalTransferResult :=
  let deed := x.deed.orElse fun _ => x.closing.map (·.deed)
  let isReorganization := x.reorganization.isSome
  let timely := x.confirmed.any (fun t => deed.any (fun p => LocalLevies.withinFive t p.signed))
  let grounds : List LocalLevies.Ground :=
    ((if isReorganization then (x.confirmed.map (LocalLevies.Ground.reorganization true)).toList else []) ++
     (if x.secRecital || x.secSpecific || x.secObedience then [.sec x.secRecital x.secSpecific x.secObedience] else []) ++
     (if x.spousalProperty || x.requiredDivision || x.signedRecital then [.marital x.spousalProperty x.requiredDivision x.signedRecital] else []) ++
     (if x.tribalGranteeFeeSimple then [.tribalReturn true x.excludesCommerce x.listedUsesOnly] else []))
  let basis := if !x.partnership then none else deed.bind fun p =>
    LocalLevies.partRealty x.continued x.retains x.ownerProportionsAndOnlyTitle x.termination x.alreadyLevied
      p.considerationOrValueCents p.remainingLiensCents
  let reported := deed.bind fun t => do
    guard (!(x.partnership && (basis.isNone || t.foreclosure.isSome || (x.continued && x.termination))))
    guard (!(isReorganization && x.confirmed.isNone))
    let u := {t with possibleExceptions := t.possibleExceptions ++ grounds}
    if let some amount := basis then
      return {u with considerationOrValueCents := amount, remainingLiensCents := 0}
    return u
  let established := (reported.map fun t => t.possibleExceptions.filterMap fun g =>
    if LocalLevies.exception t.signed g == some true then some (groundForDeed g) else none).getD []
  let settled := x.closing.bind fun c => do
    guard (!x.partnership && x.deed.isNone)
    let p ← reported
    (LocalLevies.close {c with deed := p}).toOption
  { date := deed.map (·.signed)
    levy := reported.bind fun q => (LocalLevies.transfer q).toOption
    timely := timely
    grounds := established
    locality := deed.map (fun p => match p.locality with | .unincorporatedOrNoCity => 0 | .cityHalf => 1 | .separateCity _ => 2)
    partnerBasis := basis
    houseCosts := settled.map (fun t => (t.sellerExpense,t.addedBuyerBasis))
    taxes := settled.map (fun t => (t.income.usTax,t.income.stateTax)) }

def applyLevyDocumentTax (x : DocumentTransfer) := some (levyDocumentTax x)
def homeTransferTax : DocumentTransfer := {closing := some (LocalLevies.saleScenario true)}

def thresholdDeed (cents : Nat) : DocumentTransfer := {deed := some (LocalLevies.exampleDeed cents)}

theorem deed_excess_and_half_cent :
    (levyDocumentTax (thresholdDeed 10000)).levy.map (·.totalCents) = some 0 ∧
    (levyDocumentTax (thresholdDeed 10001)).levy.map (·.cityHalfCents) = some 55 ∧
    (levyDocumentTax (thresholdDeed 50001)).levy.map (·.totalCents) = some 110 := by decide +kernel

def reportedRealty11911Rows (x : DocumentTransfer) : TradeRows :=
  let v := levyDocumentTax x
  let city := fractionProjection (v.levy.filter fun _ => v.locality == some 1) (fun r => (Int.ofNat r.cityHalfCents,200))

  [[centProjection v.levy (fun z => z.countyBeforeCredit)],
   [city],
   [fractionProjection v.levy (fun r => (Int.ofNat r.creditHalfCents,200))]]

def reportedRealty11923Rows (x : DocumentTransfer) : TradeRows :=
  let v := levyDocumentTax x
  let ok (b : Bool) := traceIf b "Applicable"
  let reason (k : Nat) := ok (v.grounds.contains k)
  let org (kind : TransferReorganization) := ok (x.reorganization == some kind && v.timely)

  [[reason 23],
   [org .bankruptcy],
   [org .railroadEquity],
   [org .corporateEquity],
   [org .identityOnly],
   [ok v.timely]]

def reportedRealty11924Rows (x : DocumentTransfer) : TradeRows :=
  let v := levyDocumentTax x
  let ok (b : Bool) := traceIf b "Applicable"
  let reason (k : Nat) := ok (v.grounds.contains k)

  [[reason 24],
   [ok x.secRecital],
   [ok x.secSpecific],
   [ok x.secObedience]]

def reportedRealty11925Rows (x : DocumentTransfer) : TradeRows :=
  let v := levyDocumentTax x
  let ok (b : Bool) := traceIf b "Applicable"
  let reason (k : Nat) := ok (v.grounds.contains k)

  [[reason 25,ok (x.partnership && x.continued && x.retains)],
   [ok x.continued],
   [ok x.retains],
   [centProjection (v.partnerBasis.filter fun _ => x.termination) id],
   [ok (x.termination && x.alreadyLevied)],
   [ok x.ownerProportionsAndOnlyTitle]]

def reportedRealty11927Rows (x : DocumentTransfer) : TradeRows :=
  let v := levyDocumentTax x
  let ok (b : Bool) := traceIf b "Applicable"
  let reason (k : Nat) := ok (v.grounds.contains k)

  [[reason 27],
   [ok x.signedRecital]]

def reportedRealty11931Rows (x : DocumentTransfer) : TradeRows :=
  let v := levyDocumentTax x
  let county (place : Nat) (b : Bool) := fractionProjection (v.levy.filter fun _ => b && v.locality == some place) (fun r => (Int.ofNat r.countyHalfCents,200))
  let city := fractionProjection (v.levy.filter fun _ => v.locality == some 1) (fun r => (Int.ofNat r.cityHalfCents,200))

  [[centProjection v.levy (fun z => z.totalCents)],
   [county 0 x.unincorporated],
   [county 1 true,city],
   [county 2 true],
   [county 0 (!x.unincorporated)]]

def reportedRealty11935Rows (x : DocumentTransfer) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.administrativeAppeal],
   [traceIf x.valueDetermined "Property assessment independent of transfer-tax valuation"]]

def reportedRealty11930_5Rows (x : DocumentTransfer) : TradeRows :=
  let v := levyDocumentTax x
  let ok (b : Bool) := traceIf b "Applicable"
  let reason (k : Nat) := ok (v.grounds.contains k)

  [[reason 30],
   [ok (x.tribalGranteeFeeSimple && x.excludesCommerce && x.listedUsesOnly)],
   [dateIf true ⟨2031,1,1⟩]]

def realtyDocumentTaxCalcRule (k : String) (x : DocumentTransfer) : Option (Resolution LocalTransferResult) := do
  guard (["CA:11911@RTC11911.19671332","CA:11923@RTC11923.200950059","CA:11924@RTC11924.19671332","CA:11925@RTC11925.1999751","CA:11927@RTC11927.1992163133","CA:11931@RTC11931.196817","CA:11935@RTC11935.20096226","CA:11930.5@RTC11930.5.20265842"].contains k)
  let r ← applyLevyDocumentTax x
  return .onlyWhen true r r

theorem realtyDocumentTaxCalc_exact (k : String) (x : DocumentTransfer) (r : LocalTransferResult) :
    resolve (realtyDocumentTaxCalcRule k) x = some r ↔ permits (realtyDocumentTaxCalcRule k) x r :=
  prescribed_effect _ _ _

inductive RealtyDocumentTaxQuestion where
  | reportedRealty11911 (facts : DocumentTransfer)
  | reportedRealty11923 (facts : DocumentTransfer)
  | reportedRealty11924 (facts : DocumentTransfer)
  | reportedRealty11925 (facts : DocumentTransfer)
  | reportedRealty11927 (facts : DocumentTransfer)
  | reportedRealty11931 (facts : DocumentTransfer)
  | reportedRealty11935 (facts : DocumentTransfer)
  | reportedRealty11930_5 (facts : DocumentTransfer)
  deriving Repr, ToJson, FromJson

def realtyDocumentTaxPlan : RealtyDocumentTaxQuestion → Plan TradeEffect
  | .reportedRealty11911 x => ⟨"CA:11911@RTC11911.19671332",reportedRealty11911Rows x⟩
  | .reportedRealty11923 x => ⟨"CA:11923@RTC11923.200950059",reportedRealty11923Rows x⟩
  | .reportedRealty11924 x => ⟨"CA:11924@RTC11924.19671332",reportedRealty11924Rows x⟩
  | .reportedRealty11925 x => ⟨"CA:11925@RTC11925.1999751",reportedRealty11925Rows x⟩
  | .reportedRealty11927 x => ⟨"CA:11927@RTC11927.1992163133",reportedRealty11927Rows x⟩
  | .reportedRealty11931 x => ⟨"CA:11931@RTC11931.196817",reportedRealty11931Rows x⟩
  | .reportedRealty11935 x => ⟨"CA:11935@RTC11935.20096226",reportedRealty11935Rows x⟩
  | .reportedRealty11930_5 x => ⟨"CA:11930.5@RTC11930.5.20265842",reportedRealty11930_5Rows x⟩

abbrev realtyDocumentTaxRule := readPlan realtyDocumentTaxPlan
theorem realtyDocumentTax_cases (k : String) (x : RealtyDocumentTaxQuestion) (v : Judgments TradeEffect) :
    resolve (realtyDocumentTaxRule k) x = some v ↔ permits (realtyDocumentTaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
