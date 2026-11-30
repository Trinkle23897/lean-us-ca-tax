import TaxLaw.CostPreviouslyDeducted

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open AssetCharacterLaw (Housing Era Elements Additions Taking)
open Markets (Conveyance)

-- One element in one statutory period. Enter enterprise-level and
-- element-level straight-line adjustments after statutory exclusions.
structure BuildingSlice where
  origin : Housing
  moreThanYear : Bool
  adjustments : Nat
  straight : Nat
  additional167kOr191 : Nat
  macrs : Bool := true
  renewalOptionMonths : Nat := 0
  monthsAllowed : Nat := 0
  placedBeforeCompletion : Bool := false
  additions : Option Additions := none
  improvementValue : Nat := 0
  beginningBasis : Nat := 0
  deriving Repr, ToJson, FromJson

def BuildingSlice.extra (s : BuildingSlice) :=
  Markets.additional s.moreThanYear ⟨s.adjustments,s.straight,s.additional167kOr191,.ordinary⟩

structure RealRecovery where
  proceedsOrValue : Nat
  adjustedBasis : Nat
  realAndEverDepreciableOutside1245 : Bool
  slices : List BuildingSlice
  index : Nat
  transfer : Conveyance
  purchased1033 : Bool := false
  corporateStockValue : Nat := 0
  new1250CostOrValue : Nat := 0
  distributionAt100Percent : Option DistributionGain := none
  unrelatedUseCeased : Bool := false
  holding : AssetCharacterLaw.Holding
  corporate : Bool := false
  deriving Repr, ToJson, FromJson

namespace RealRecovery
def gain (x : RealRecovery) := x.proceedsOrValue-x.adjustedBasis
def parts (x : RealRecovery) (ca : Bool) (period : Era) : Option (List (Nat × Nat)) := do
  let elements := x.slices.filter fun s=>AssetCharacterLaw.era ca s.origin.attributedStamp==period
  elements.mapM fun s => do
    let r ← AssetCharacterLaw.rate ca s.origin
    return (s.extra,r)
def assembled (x : RealRecovery) (ca : Bool) : Option Elements := do
  guard (x.realAndEverDepreciableOutside1245 && !x.slices.isEmpty && AssetCharacterLaw.dates x.holding)
  return ⟨← x.parts ca .last,← x.parts ca .intermediate,← x.parts ca .first,x.gain⟩
def tentative (x : RealRecovery) (ca : Bool) := do
  let q ← x.assembled ca
  return (AssetCharacterLaw.assemble q).2.2.2
def replacement (x : RealRecovery) (tentativeGain : Nat) : Option Taking :=
  match x.transfer with
  | .replaced1031_1033 g _ => some ⟨tentativeGain,g,x.corporateStockValue,x.new1250CostOrValue⟩
  | _ => none
def total (x : RealRecovery) (ca : Bool) : Option Nat := do
  let g ← x.tentative ca
  if let some p := x.replacement g then return (AssetCharacterLaw.award p).1
  AssetCharacterLaw.otherReal (g,x.transfer)

def periodRows (x : RealRecovery) : List EstimateLine :=
  let o := x.assembled false
  let v := o.getD ⟨[],[],[],0⟩
  let ok := o.isSome
  let (a,b,c,_) := AssetCharacterLaw.assemble v
  let answer := fun (q : Nat × Nat)=>fractionLine ok q.1 (100*q.2)
  let recent := AssetCharacterLaw.amount v.recent
  let middle := AssetCharacterLaw.amount v.middle
  let s := x.slices[x.index]?
  let h := (s.map (·.origin)).getD (AssetCharacterLaw.housing 0)
  let newest := s.isSome && AssetCharacterLaw.era false h.attributedStamp== .last
  let mid := s.isSome && AssetCharacterLaw.era false h.attributedStamp== .intermediate
  let rate := fun k=>rateAtRow (s.isSome && ok && k) ((AssetCharacterLaw.rate false h).getD 0) 100
  let t := metTest
  let sum := baseLine ok
  let allowed := (s.map (·.monthsAllowed)).getD 0
  let extension := (s.map (·.renewalOptionMonths)).getD 0
  [knownDollars (x.total false) ++ missingEstimate (x.realAndEverDepreciableOutside1245 && !ok) "Check elements, units and dates.",
   sum (min recent v.gain),sum recent,sum v.gain,answer a,rate newest,
   rate (newest && h.qualifyingMortgageAndRestrictions && !h.b4Adjustment),
   rate (newest && (h.individualEligibleDwelling || AssetCharacterLaw.many h) && !h.b4Adjustment),
   rate (newest && h.qualifies167kRehabilitation),rate (newest && h.loanUnderHousingActTitleV && !h.b4Adjustment),
   rate (newest && !AssetCharacterLaw.longBase false h && !h.qualifies167kRehabilitation),
   t (newest && AssetCharacterLaw.many h && !h.b4Adjustment),
   sum (min middle (v.gain-recent)),sum middle,sum (v.gain-recent),answer b,rate mid,
   rate (mid && h.contractBindingFrom.any (·≤19690724) && !h.b4Adjustment),
   rate (mid && h.qualifyingMortgageAndRestrictions && !h.b4Adjustment),
   rate (mid && h.residentialRental && !h.b4Adjustment && !AssetCharacterLaw.shortBase false h),
   rate (mid && h.qualifies167kRehabilitation),rate (mid && !AssetCharacterLaw.shortBase false h &&
     !AssetCharacterLaw.longBase false h && !h.qualifies167kRehabilitation),t (mid && h.b4Adjustment),
   sum (min (AssetCharacterLaw.amount v.early) (v.gain-recent-middle)),sum (AssetCharacterLaw.amount v.early),
   sum (v.gain-recent-middle),answer c,rate (!newest && !mid),numbers ok 1990,numbers x.corporate 291,
   t s.isSome,knownDollars (s.map BuildingSlice.extra),t (extension>0),numbers (extension>0) extension,
   taxLine (extension>0) ("Extend by " ++ toString (min (3*extension) (2*allowed)) ++ "/3 month(s)."),
   knownDollars (s.map (·.adjustments)),knownDollars (s.map (·.additional167kOr191)),knownDollars (s.map (·.straight)),
   t (s.any (·.macrs)),t (s.any fun z=> !z.macrs)]

def replacementRows (x : RealRecovery) : List EstimateLine :=
  let r := (x.tentative false).bind x.replacement
  let taking := r.getD ⟨0,0,0,0⟩
  let (inc,skipped) := AssetCharacterLaw.award taking
  let b := baseLine r.isSome
  let u := x.distributionAt100Percent
  let gift := match x.transfer with | .gift => true | _ => false
  let death := match x.transfer with | .death income => !income | _ => false
  let h := x.holding
  let ok := AssetCharacterLaw.dates h
  let p := r.isSome && x.purchased1033
  let t := metTest
  [t x.realAndEverDepreciableOutside1245,t gift,t death,knownDollars (transferredLimit x.transfer),
   b inc,b (taking.otherwiseRecognized+taking.additional1033StockValue),b (taking.beforeRules-taking.valueOrCostOfNew1250),
   b taking.additional1033StockValue,b (taking.beforeRules-taking.valueOrCostOfNew1250),b taking.beforeRules,b taking.valueOrCostOfNew1250,
   t p,baseLine p (x.new1250CostOrValue-skipped),baseLine p (x.gain - max taking.otherwiseRecognized inc - skipped),t (r.isSome && !p),b skipped,
   t u.isSome,knownDollars (u.bind DistributionGain.attributed),knownDollars (u.map (·.immediateFairValueRecapture)),
   knownDollars (u.map (·.attributed751b)),t (unrelatedBusinessAfter x.transfer),
   taxLine x.unrelatedUseCeased "Deemed disposition at cessation of unrelated use.",
   quarterDate (ok && h.earlierDefaultProceedingsOrSpecifiedDate.isSome) (AssetCharacterLaw.last h),
   t ok,quarterDate ok (AssetCharacterLaw.first h),t (ok && !h.constructed),t (ok && h.constructed),
   numbers (ok && h.referenceBasis123) h.periodFromTransferor]

def elementRows (x : RealRecovery) : List EstimateLine :=
  let s := x.slices[x.index]?
  let h := (s.map (·.origin)).getD (AssetCharacterLaw.housing 0)
  let period := AssetCharacterLaw.era false h.attributedStamp
  let q := x.assembled false
  let list := (x.parts false period).getD []
  let total := AssetCharacterLaw.amount list
  let k := (s.map BuildingSlice.extra).getD 0
  let m := (q.map fun v=>if period== .last then 0 else
    AssetCharacterLaw.amount v.recent+(if period== .first then AssetCharacterLaw.amount v.middle else 0)).getD 0
  let share := (min total (x.gain-m))*k
  let r := (AssetCharacterLaw.rate false h).getD 0
  let ok := s.isSome && q.isSome && total>0
  let a := s.bind (·.additions)
  let c := a.getD ⟨0,0,[]⟩
  let separate := a.any AssetCharacterLaw.bigEnough
  let periodTotal := AssetCharacterLaw.countForPeriod c
  let early := s.any (·.placedBeforeCompletion)
  let basis := (s.map (·.beginningBasis)).getD 0
  let value := (s.map (·.improvementValue)).getD 0
  let t := metTest
  [knownDollars (x.tentative false),fractionLine ok (share*r) (100*total),fractionLine ok share total,rateAtRow ok r 100,
   t s.isSome,t s.isSome,t separate,t early,t (s.isSome && !early && !separate),t a.isSome,baseLine separate periodTotal,
   fractionLine a.isSome c.adjustedBasisAtPeriodStart 4,fractionLine a.isSome c.basisIgnoring1016AtPeriodStart 10,
   baseLine a.isSome 5000,taxLine a.isSome "Use basis at later start of 36 months or ownership.",
   baseLine a.isSome periodTotal,baseLine a.isSome 2000,fractionLine a.isSome basis 100,
   taxLine (separate && !AssetCharacterLaw.significant value basis) "Use month start nearest the tax-year midpoint.",
   baseLine a.isSome value,taxLine q.isSome "Adjust basis under regulations.",t x.realAndEverDepreciableOutside1245]

def lines (x : RealRecovery) := x.periodRows ++ x.replacementRows ++ x.elementRows
end RealRecovery

def rentAndReplace (units : Nat) : RealRecovery :=
  {proceedsOrValue:=250000, adjustedBasis:=170000, realAndEverDepreciableOutside1245:=true,
   slices:=[{origin:=AssetCharacterLaw.housing units,moreThanYear:=true,adjustments:=80000,straight:=20000,additional167kOr191:=0}],
   index:=0,transfer:= .replaced1031_1033 3000 0,purchased1033:=true,corporateStockValue:=2000,new1250CostOrValue:=32000,
   holding:=⟨true,⟨2015,2,2⟩,⟨2025,11,1⟩,none,false,0⟩}

theorem taking_and_subsidy_threshold :
    (rentAndReplace 84).tentative false=some 60000 ∧ (rentAndReplace 85).tentative false=some 42600 ∧
    (rentAndReplace 84).total false=some 28000 ∧ (rentAndReplace 85).total false=some 10600 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
