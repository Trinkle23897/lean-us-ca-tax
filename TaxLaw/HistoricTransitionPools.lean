import TaxLaw.TransitionTax
import TaxLaw.InsuranceCorporationTax

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Markets (Fraction)
structure TransitionEarnings where
  post1986ForSpecifiedPeriods : Int
  distributionsToAddBack : Nat := 0
  usTaxableECI : Nat := 0
  previouslyIncluded959 : Nat := 0
  otherOwnersRegulatoryAdjustment : Nat := 0
  deriving Repr, ToJson, FromJson
def post1986EP (e : TransitionEarnings) := e.post1986ForSpecifiedPeriods+e.distributionsToAddBack
def historicalDeferred (cfc : Bool) (e : TransitionEarnings) :=
  post1986EP e - e.usTaxableECI - (if cfc then e.previouslyIncluded959+e.otherOwnersRegulatoryAdjustment else 0)
structure ForeignCashPosition where
  money : Nat := 0
  receivables : Nat := 0
  payables : Nat := 0
  activeMarket : Nat := 0
  paperDepositsAndGovernment : Nat := 0
  foreignCurrency : Nat := 0
  underOneYear : Nat := 0
  equivalentAsset : Nat := 0
  duplicateDemonstrated : Nat := 0
  disregardedReduction : Nat := 0
  deriving Repr, ToJson, FromJson
def netReceivables965 (s : ForeignCashPosition) := s.receivables-s.payables
def liquidAssets965 (s : ForeignCashPosition) :=
  s.activeMarket+s.paperDepositsAndGovernment+s.foreignCurrency+s.underOneYear+s.equivalentAsset
def foreignLiquidity (s : ForeignCashPosition) :=
  netReceivables965 s+liquidAssets965 s+s.money+s.disregardedReduction-s.duplicateDemonstrated
structure TransitionUnit where
  cfc : Bool
  domesticCompanyShareholder : Bool
  pfic : Bool
  asOfNovemberSFCAndUSOwner : Bool
  -- The verified §951(a)(2) share is constant at all measurement dates
  -- and equals the relevant common-stock liquidation share for deficits.
  share : Fraction
  november : TransitionEarnings
  december : TransitionEarnings
  finalCash : ForeignCashPosition := {}
  previous : ForeignCashPosition := {}
  previousTwo : ForeignCashPosition := {}
  noncorporateDeemedForCashOnly : Bool := false
  deriving Repr, ToJson, FromJson
def specified965 (t : TransitionUnit) := t.cfc || (t.domesticCompanyShareholder && !t.pfic)
def share965 (r : Fraction) : Rat := (r.owned : Rat)/r.total
def doubleDate965 (t : TransitionUnit) : Int :=
  max (historicalDeferred t.cfc t.november) (historicalDeferred t.cfc t.december)
def positive965 (t : TransitionUnit) : Nat :=
  if specified965 t && !t.noncorporateDeemedForCashOnly then (doubleDate965 t).toNat else 0
def negative965 (t : TransitionUnit) : Nat :=
  if specified965 t && !t.noncorporateDeemedForCashOnly && positive965 t == 0 && t.asOfNovemberSFCAndUSOwner
  then (-post1986EP t.november).toNat else 0
def take965 (t : TransitionUnit) (f : TransitionUnit → Nat) : Rat :=
  if specified965 t then share965 t.share * f t else 0
structure TransitionAffiliate where
  controlledValue : Fraction
  ownInclusion : Nat
  unusedDeficit : Nat
  deriving Repr, ToJson, FromJson
structure TransitionPool where
  exampleUnit : TransitionUnit
  others : List TransitionUnit
  ownGroupValue : Fraction
  commonParentOrSeparate : Bool
  affiliates : List TransitionAffiliate
  designatedUnitDeficit : Option Nat
  qualifiedDesignatedUnitDeficit : Nat
  measurementsDollarsDeficitDesignationOwnershipAndSingleYearVerified : Bool
  deriving Repr, ToJson, FromJson
def total965 (x : TransitionPool) (f : TransitionUnit → Nat) : Rat :=
  ((x.exampleUnit::x.others).map (fun t => take965 t f)).sum
def groupShare965 (x : TransitionPool) : Rat :=
  if x.commonParentOrSeparate then 1 else share965 x.ownGroupValue
def affiliate965 (x : TransitionPool) (f : TransitionAffiliate → Nat) : Rat :=
  (x.affiliates.map (fun s => share965 s.controlledValue * f s)).sum
structure TransitionAggregate where
  before : Rat
  deficit : Rat
  localUsed : Rat
  groupExcess : Rat
  weight : Rat
  groupWeights : Rat
  groupUsed : Rat
  unitLocalReduction : Rat
  unitGroupReduction : Rat
  unitDesignation : Rat
  net : Rat
  last : Rat
  middle : Rat
  first : Rat
  cash : Rat
  deriving Repr, DecidableEq
def transitionRollup (x : TransitionPool) : TransitionAggregate :=
  let p := total965 x positive965
  let d := total965 x negative965
  let use := min p d
  let weight := groupShare965 x * (p-use)
  let total := weight + affiliate965 x (·.ownInclusion)
  let unused := groupShare965 x * (d-use) + affiliate965 x (·.unusedDeficit)
  let alloc := if total > 0 then min unused total * weight/total else 0
  let unitShare := if p > 0 then take965 x.exampleUnit positive965 / p else 0
  let designated := if d ≤ p then take965 x.exampleUnit negative965 else (x.designatedUnitDeficit.getD 0 : Nat)
  let cash := fun (m : TransitionUnit → ForeignCashPosition) => total965 x (fun t => foreignLiquidity (m t))
  let a := cash (·.finalCash)
  let b := cash (·.previous)
  let c := cash (·.previousTwo)
  ⟨p,d,use,unused,weight,total,alloc,use*unitShare,alloc*unitShare,designated,
   p-use-alloc,a,b,c,max a ((b+c)/2)⟩
def transitionRollupValid (x : TransitionPool) : Bool :=
  let s := transitionRollup x
  let deficit := take965 x.exampleUnit negative965
  x.measurementsDollarsDeficitDesignationOwnershipAndSingleYearVerified && x.ownGroupValue.valid &&
  (x.exampleUnit::x.others).all (fun t => t.share.valid &&
    [t.finalCash,t.previous,t.previousTwo].all (fun v =>
      v.duplicateDemonstrated ≤ netReceivables965 v+v.activeMarket+v.underOneYear)) &&
  x.affiliates.all (fun t => t.controlledValue.valid && (t.unusedDeficit == 0 || t.ownInclusion == 0)) &&
  (deficit == 0 || s.before ≥ s.deficit || x.designatedUnitDeficit.isSome) &&
    s.unitDesignation ≤ min s.localUsed deficit && s.localUsed ≤ s.unitDesignation + (s.deficit-deficit) &&
    (x.qualifiedDesignatedUnitDeficit : Rat) ≤ s.unitDesignation
def closingForeignUnit (a b : Int) : TransitionUnit :=
  {cfc := true,domesticCompanyShareholder := true,pfic := false,asOfNovemberSFCAndUSOwner := true,
   share := ⟨1,1⟩,november := {post1986ForSpecifiedPeriods := a},december := {post1986ForSpecifiedPeriods := b}}
def closingGroup965 : TransitionPool :=
  let unit := {closingForeignUnit (-500) 150000 with
    finalCash := {money := 10000,receivables := 8000,payables := 6000},
    previous := {money := 40000},previousTwo := {money := 20000}}
  ⟨unit,[closingForeignUnit (-20000) (-35000)],⟨1,1⟩,true,[⟨⟨4,5⟩,0,31250⟩],none,0,true⟩
set_option maxRecDepth 50000 in
theorem surplus_priority_and_group_weight :
    negative965 (closingForeignUnit (-500) 150000) = 0 ∧
    negative965 (closingForeignUnit (-500) 0) = 500 ∧
    transitionRollupValid closingGroup965 = true ∧
    (let v := transitionRollup closingGroup965
     (v.unitLocalReduction,v.unitGroupReduction,v.net,v.cash) = (20000,25000,105000,30000)) :=
  by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
