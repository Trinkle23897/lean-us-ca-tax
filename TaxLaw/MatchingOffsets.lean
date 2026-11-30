import TaxLaw.ExemptionComponents
import TaxLaw.OptionsAndDelivery

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Disposition
open ReplacementLaw (RiskID OpenPosition Subject attributed)
deriving instance Repr, ToJson, FromJson for Assets.Paired, Assets.Wash

structure SecurityPair where
  facts : Assets.Wash
  newShort : Bool
  futures : Bool
  cashSettled : Bool
  deriving Repr, ToJson, FromJson

def SecurityPair.lines (x : SecurityPair) : List EstimateLine :=
  let w := x.facts
  let active := Assets.washMatches w && !w.dealerOrdinary
  let short := match w.paired with | .shortLoss _ => active | _ => false
  let (q,denied,basis,_) := Assets.washTerms w
  [baseLine active denied ++ taxLine w.dealerOrdinary "Ordinary-course dealer exception.",
   numbers (active && w.replacementUnits<w.soldUnits) q,numbers (active && w.replacementUnits≥w.soldUnits) q,
   baseLine (active && basis.isSome) (basis.getD 0),baseLine short denied,metTest (short && !x.newShort),
   metTest (short && x.newShort),numbers (short && x.futures) 1234,
   taxLine (active && x.cashSettled) "Cash settlement does not remove the wash-sale rule."]

inductive RiskTrigger
  | common | altered | maturity | packaged | margin | otherTest | none
  deriving Repr, ToJson, FromJson, DecidableEq

structure OffsetFile where
  exposure : Positions
  trigger : RiskTrigger
  subject : Subject
  holder : ReplacementLaw.Control
  year : LossYear
  identifiedAt : RiskID
  index : Nat
  selectedGain : OpenPosition
  hedge : Bool
  call : Option Call
  some1256 : Bool
  all1256 : Bool
  liability : Bool
  account : Bool
  mixedAnnualNet : Int
  mixedCharacter : Bool
  lossThroughDelivery : Bool
  contractValue : Nat
  deliveredValue : Nat
  deriving Repr, ToJson, FromJson

namespace OffsetFile
def pairing (x : OffsetFile) : Positions :=
  {x.exposure with
    heldBySelfSpouseConsolidatedOrTaxedThroughEntity := x.exposure.heldBySelfSpouseConsolidatedOrTaxedThroughEntity && attributed x.holder
    marketedOffsetOrLowerCombinedMargin := x.trigger== .packaged || x.trigger== .margin
    sameOrAlteredSimilarMaturityOrOtherPrescribed := [RiskTrigger.common,.altered,.maturity,.otherTest].contains x.trigger }
def decision (x : OffsetFile) : Option Straddle := do
  let callExcluded ← match x.call with
    | none => some false
    | some c => (optionTerms c).map (·.outside1092a)
  let i := x.identifiedAt
  let screen : Identification :=
    ⟨i.made<min i.dayCloses (i.regulatoryTime.getD i.dayCloses),i.clearRecordOfEachOffsetPair,
     i.evidenceForEachRequiredComparison.all (fun z=>z.2≤z.1),i.inLarger⟩
  return ⟨x.pairing,x.hedge,callExcluded,x.all1256,{x.year with id:=screen}⟩
-- The outer option records missing findings, the inner option nonapplication.
def allocation (x : OffsetFile) := x.decision.bind ReplacementLaw.lossAllowed

def lossRows (x : OffsetFile) : List EstimateLine :=
  let i := x.identifiedAt
  let listed := ReplacementLaw.submitted i
  let value := x.allocation.join
  let normal := value.isSome && !listed
  let special := value.isSome && listed
  let v := value.getD ⟨0,0,1,[]⟩
  let gain := x.year.positions.map (fun p => p.valueWhenDetermined-p.valueWhenIdentified)
  let weight := v.basisIncreaseNumerators[x.index]?
  let fallback := special && gain.sum==0
  let w := x.selectedGain
  let (total,disclose) := ReplacementLaw.gainsByYear w
  let mixed := x.some1256 && !x.all1256
  let acc := mixed && x.account
  let t := metTest
  [baseLine normal v.availableNow ++ missingEstimate x.allocation.isNone "Confirm call terms, group and regulations.",
   baseLine normal v.succeedingYearSubjectToSameLimit,t special,t special,
   fractionLine (special && weight.isSome) (weight.getD 0) v.denominator,
   t fallback,t x.year.fallbackReasonableConsistentVerified,baseLine special x.year.totalLossIncludingUnidentifiedCarry,
   baseLine special 0,t listed,t (i.made<min i.dayCloses (i.regulatoryTime.getD i.dayCloses)),
   t (i.made<i.dayCloses),t (i.regulatoryTime.any (i.made<·)),t (i.evidenceForEachRequiredComparison.all (fun z=>z.2≤z.1)),
   t (!i.inLarger),t i.clearRecordOfEachOffsetPair,t (special && x.liability),t listed,t value.isSome,
   baseLine true total,knownDollars w.heldYearEndAndWouldRecognizeLastBusinessDay,baseLine true w.realizedButUnrecognizedYearEnd,
   baseLine (special && x.index<gain.length) (gain[x.index]?.getD 0),t disclose,t disclose,baseLine disclose total,
   t (!disclose),t w.identified,t w.section1221a1or2Or1256eHedge,t (!w.nonExcludedLossInYear),
   taxLine value.isSome "Use the coordinated wash sale, holding period and short sale rules.",t mixed,t mixed,
   t (mixed && !x.account),t acc,taxLine mixed "Net before §1256.",taxLine acc "Disapply §1233(d).",
   t acc,fractionLine (acc && x.mixedAnnualNet>0) x.mixedAnnualNet.toNat 2,
   fractionLine (acc && x.mixedAnnualNet<0) ((-x.mixedAnnualNet).toNat*2) 5,
   t mixed,t x.mixedCharacter]

def callRows (x : OffsetFile) : List EstimateLine :=
  let p := x.pairing
  let candidate := x.call.isSome
  let c := x.call.getD (callExample 0)
  let option := x.call.bind optionTerms
  let eligible := option.any (·.qualified)
  let spot := underlying c
  let a := 100*ReplacementLaw.anchor c
  let lower := c.expirationDays>90 && c.strikeCents>5000
  let small := spot≤2500 && a<85*spot
  let gap := spot≤15000 && a<100*(spot-1000)
  let later := candidate && c.lossClosedThisYearGainLater
  let exc := option.any (·.outside263g)
  let t := metTest
  let ct := fun k => t (candidate && k)
  let cut := fun k => fractionLine (option.isSome && k) (ReplacementLaw.threshold c) 10000
  let price := installmentLine candidate
  let reason := fun j => t (presumed p && x.trigger==j)
  [t (offsets p),t (offsets p),t p.substantialDiminution,t p.crossesIdentifiedBoundary,t (presumed p),
   reason .common,reason .altered,reason .maturity,reason .packaged,reason .margin,reason .otherTest,t p.inverseValues,t p.rebutted,
   t exc,t eligible,ct c.onlyOptionAndStockNoLargerStraddle,taxLine exc "Excluded from §263(g)."
    ++ taxLine (option.any (·.outside1092a)) "Excluded from §1092(a).",
   t eligible,ct c.approvedMarket,ct (c.expirationDays>30),t (option.any (fun r=>100*c.strikeCents≥r.benchmarkHundredthsOfCent)),
   ct (!c.ordinaryOrDealerBusiness),ct (!c.ordinaryOrDealerBusiness),
   t (option.any (fun r=>100*c.strikeCents<r.benchmarkHundredthsOfCent)),cut true,ct lower,ct (c.expirationDays>90),
   ct (c.strikeCents>5000),cut lower,ct small,ct (spot≤2500),ct (a<85*spot),cut small,ct gap,
   ct (spot≤15000),ct (a<100*(spot-1000)),cut gap,t (exc && !option.any (·.outside1092a)),
   t later,t later,ct (c.otherHeldAfterwardsDays246<30),numbers candidate c.otherHeldAfterwardsDays246,
   price c.strikeCents,price spot,price c.lastCloseCents,installmentLine (candidate && 10*c.openingCents>11*c.lastCloseCents) c.openingCents,
   missingEstimate (candidate && option.isNone) "Check regulatory benchmark or extended term."]

def propertyRows (x : OffsetFile) : List EstimateLine :=
  let collective := ReplacementLaw.connectedGroup x.subject
  let personal := personalProperty (ReplacementLaw.ownedType x.subject)
  let common := match x.subject with | .commonStock .. => true | _ => false
  let currency := match x.subject with | .currency d _ i r => (d,i && !r) | _ => (false,false)
  let (spouse,group,pass) := match x.holder with
    | .spouse => (true,false,false)
    | .consolidated1501 => (false,true,false)
    | .throughEntity a e => (false,false,a && !e)
    | _ => (false,false,false)
  let c := x.call.bind optionTerms
  let d := x.lossThroughDelivery && x.decision.any appliesToStraddle
  let t := metTest
  [t personal,t personal,t (personal && attributed x.holder),t (common || collective),
   t (personal && (common || collective)),t (personal && common),t collective,taxLine collective "Aggregate §1504(a) corporations.",
   t (spouse || group),t (spouse || group),t spouse,t group,t pass,t (x.some1256 && !x.all1256),
   t (x.all1256 && ReplacementLaw.submitted x.identifiedAt),numbers (x.all1256 || x.some1256) 1256,t currency.1,t currency.2,
   t d,baseLine d x.contractValue,baseLine d x.deliveredValue,t x.hedge,t (c.any (·.suspendStockPeriod)),
   taxLine (c.any (·.longOptionLoss)) "Long-term option loss.",taxLine (c.any (·.suspendStockPeriod)) "Exclude grantor days.",
   numbers (offsets x.pairing && !c.any (·.outside263g)) 263]

def lines (x : OffsetFile) := x.lossRows ++ x.callRows ++ x.propertyRows
end OffsetFile

def offsetShareFile (k : Nat) : OffsetFile :=
  ⟨ReplacementLaw.shortPut,.common,.commonStock true true,.self,straddleExample 0,⟨3,2,none,false,false,[]⟩,0,
   ⟨some 3000,0,false,true,false,false⟩,false,some (callExample k),false,false,false,false,0,false,false,0,0⟩
def repurchasedShares : SecurityPair :=
  ⟨⟨⟨2025,2,1⟩,⟨2025,3,3⟩,.longLoss true,true,false,14,175,75,16,true⟩,false,false,false⟩

theorem loss_straddle_after_call_closes :
    ((offsetShareFile 1).allocation.join.map (·.succeedingYearSubjectToSameLimit))=some 9000 ∧
    (offsetShareFile 2).allocation=some none ∧ Assets.washMatches repurchasedShares.facts=true ∧
    (Assets.washTerms repurchasedShares.facts).2.1=1050 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
