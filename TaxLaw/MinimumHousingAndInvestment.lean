import TaxLaw.MinimumPaidAndCarried
import TaxLaw.CapitalizingCirculation
import TaxLaw.ContractMethod
import TaxLaw.HousingDebt

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Interest (Residence Dwelling)
open Alt (Asset)
deriving instance Repr, ToJson, FromJson for Asset

structure Housing56 where
  qualifiedInterest163h3 : Nat := 0
  acquisitionConstructionOrImprovement : Bool := false
  dwelling : Dwelling := .other
  homeAtAccrual : Residence := .other
  includesAppurtenance : Bool := false
  refinanceOfQualifyingDebt : Bool := false
  principalNow : Nat := 0
  replacedPrincipal : Nat := 0
  debtIncurred : Nat := 20250101
  securedAtIncurrenceByPrincipal : Bool := false
  securedAtIncurrenceByQualifiedDwellingInFamilyUse : Bool := false
  deriving Repr, ToJson, FromJson

def homeAtAccrual56 (h : Housing56) :=
  Interest.residence h.homeAtAccrual &&
    Interest.housingUse h.homeAtAccrual h.dwelling h.acquisitionConstructionOrImprovement false

def legacy56 (h : Housing56) :=
  h.debtIncurred < 19820701 &&
    (h.securedAtIncurrenceByPrincipal || h.securedAtIncurrenceByQualifiedDwellingInFamilyUse)

/-- A single tranche at a uniform rate, classified by use of proceeds. -/
def minimumInterest56 (h : Housing56) : Nat :=
  if homeAtAccrual56 h || legacy56 h then h.qualifiedInterest163h3
  else if h.refinanceOfQualifyingDebt then
    (h.qualifiedInterest163h3 * min h.replacedPrincipal h.principalNow + h.principalNow/2) / h.principalNow
  else 0

def minimumDwellingRows (h : Housing56) : List EstimateLine :=
  let regular := h.qualifiedInterest163h3>0
  let app := homeAtAccrual56 h && regular
  let old := legacy56 h && regular
  let n := minimumInterest56 h
  let amt := fun valid => baseLine valid n
  let kind := fun k => taxLine (h.dwelling==k) "Qualified dwelling."
  [baseLine regular n,amt app,amt (app && h.homeAtAccrual == .principal),
   amt (app && h.dwelling != .other),
   baseLine (regular && h.refinanceOfQualifyingDebt) (min h.replacedPrincipal h.principalNow),
   taxUnless true (h.dwelling == .other) "Qualified dwelling.",
   kind .house,kind .apartment,kind .condominium,kind .nontransientMobileHome,
   taxLine (h.dwelling != .other && h.includesAppurtenance) "Include the appurtenance.",
   amt old,amt old,amt old,amt (old && h.securedAtIncurrenceByPrincipal),
   amt (old && h.securedAtIncurrenceByQualifiedDwellingInFamilyUse)]

structure MinimumNOL where
  ordinaryAfter172 : Nat := 0
  specialElection172H : Nat := 0
  beforeDeduction : Nat := 0
  lossYear : Nat := 2025
  redeterminedLoss5658 : Nat := 0
  increaseDueTo57 : Nat := 0
  preferences : Nat := 0
  reaches1987 : Nat := 0
  deriving Repr, ToJson, FromJson

def ordinaryMinimumNOL (v : MinimumNOL) :=
  min v.ordinaryAfter172 (Minimum.pct v.beforeDeduction 90)

def specialMinimumNOL (v : MinimumNOL) :=
  min v.specialElection172H (v.beforeDeduction-ordinaryMinimumNOL v)

def alternativeLoss56 (v : MinimumNOL) :=
  if v.lossYear < 1987 then v.reaches1987 else
    v.redeterminedLoss5658 - min v.preferences v.increaseDueTo57

def minimumLossRows (v : MinimumNOL) : List EstimateLine :=
  let a := ordinaryMinimumNOL v
  let b := specialMinimumNOL v
  let recent := v.lossYear ≥ 1987
  let m := baseLine true
  let pref := baseLine recent (min v.preferences v.increaseDueTo57)
  [m (a+b),m (a+b),m a,m v.ordinaryAfter172,fractionLine true (9*v.beforeDeduction) 10,
   m b,m v.specialElection172H,m (v.beforeDeduction-a),m (alternativeLoss56 v),
   m (alternativeLoss56 v),taxLine true "Adjust absorption under §172(b)(2) for this limit.",
   baseLine recent (alternativeLoss56 v),baseLine recent v.redeterminedLoss5658,
   pref,pref,baseLine (!recent) v.reaches1987]

theorem limited_loss_never_exceeds_base (v : MinimumNOL) :
    ordinaryMinimumNOL v + specialMinimumNOL v ≤ v.beforeDeduction := by
  unfold specialMinimumNOL ordinaryMinimumNOL Minimum.pct
  omega

structure AlternativeAdjustments56 where
  corporation : Bool := false
  asset : Asset
  exception168fOr168e : Bool := false
  reformTransition : Bool := false
  publicUtility : Bool := false
  certifiedPollutionControl : Bool := false
  contract : Alt.Contract
  nonWellMining : Bool := false
  spend : Alt.Spend
  lossIfCapitalized : Nat := 0
  disallowedMisc : Nat := 0
  taxes164 : Nat := 0
  deductibleAboveLine : Nat := 0
  recoveredTax : Nat := 0
  standardAndPersonalAndFiduciary : Nat := 0
  reductionUnder68 : Nat := 0
  income87 : Nat := 0
  specifiedBondGross : Nat := 0
  deductibleOnBond : Nat := 0
  interestForInvestment : Nat := 0
  netInvestmentRefiguredBeforeBonds : Int := 0
  housing : Housing56 := {}
  loss : MinimumNOL := {}
  optionExercise : Option ISO.Exercise := none
  deriving Repr, ToJson, FromJson

def annualExpense56 (q : AlternativeAdjustments56) :=
  let s := q.spend
  Alt.allocate s.k (s.otherwiseDeductible-s.electedByOwner) s.paidOrIncurred s.returnYear

def specialAllocation56 (q : AlternativeAdjustments56) :=
  let s := q.spend
  s.paidOrIncurred.valid && s.paidOrIncurred.year>1986 && s.returnYear≥s.paidOrIncurred.year &&
    s.electedByOwner≤s.otherwiseDeductible && Alt.amtSpecial s.k s.material

def adjustmentsGeneral56 (q : AlternativeAdjustments56) : List EstimateLine :=
  let a := q.asset
  let property := {a with excluded168orTransition :=
                   a.excluded168orTransition || q.exception168fOr168e || q.reformTransition}
  let read := Alt.deduction56 property
  let (ads,straight,amount) := read.getD (false,false,0)
  let cost := q.spend
  let mining := specialAllocation56 q && q.nonWellMining &&
                 (cost.k == .development || cost.k == .exploration)
  let pollution := q.certifiedPollutionControl && a.placed > 1986
  let dep := fun rule => baseLine (read.isSome && rule) amount
  let ann := annualExpense56 q
  let method := Alt.requiredMethod q.contract
  let pcm := Alt.validContract q.contract && method.article56RequiresPCM
  [taxLine true "Use alternative depreciation, accounting methods, loss deduction and bases.",
   dep ads,dep true,dep (!straight),dep (straight && !a.section1250 && !a.straightLineRegular),
   dep (a.section1250 || a.straightLineRegular),
   taxLine q.exception168fOr168e "Disapply the §56(a)(1) adjustment.",
   taxLine q.reformTransition "Respect the 1986 transition exclusion.",
   dep a.reformElection,taxLine q.publicUtility "Require the prescribed normalization method.",
   baseLine mining ann.1,baseLine mining (Alt.lossYear165 ann.2 q.lossIfCapitalized),
   baseLine mining q.lossIfCapitalized,baseLine mining ann.2,
   taxLine pcm "Use percentage of completion with §460(b)." ++
     taxLine (pcm && method.simplifiedAllocationForAMT) "Use simplified cost allocation." ++
     taxLine (Alt.validContract q.contract && method.residentialOutsideMandatoryPCM) "Residential exception.",
   baseLine true (ordinaryMinimumNOL q.loss + specialMinimumNOL q.loss),
   taxLine (pollution && Alt.usedADS a.placed) "Use ADS." ++
     taxLine (pollution && !Alt.usedADS a.placed) "Use straight line under §168.",
   taxLine (read.isSome || pollution || mining || (!q.corporation && specialAllocation56 q))
     "Carry a separate basis using the alternative allowance.",
   baseLine true q.income87]

def ordinaryExclusions56 (q : AlternativeAdjustments56) : Int :=
  (q.disallowedMisc:Int) + (q.taxes164 - q.deductibleAboveLine : Nat) +
    q.standardAndPersonalAndFiduciary - q.recoveredTax - q.reductionUnder68

def adjustmentsPerson56 (q : AlternativeAdjustments56) : List EstimateLine :=
  let p := !q.corporation
  let m := baseLine p
  let material := Alt.isResearch q.spend.k && q.spend.material
  let special := p && specialAllocation56 q && (q.spend.k == .circulation || Alt.isResearch q.spend.k)
  let v := annualExpense56 q
  let interest := m (minimumInterest56 q.housing)
  let bond : Int := (q.specifiedBondGross:Int)-q.deductibleOnBond
  let income := q.netInvestmentRefiguredBeforeBonds+bond
  let opt := q.optionExercise.bind (fun e => (ISO.calculate e).toOption)
  let iso := opt.getD default
  [signedLine p (ordinaryExclusions56 q),m (q.disallowedMisc+(q.taxes164-q.deductibleAboveLine)),
   m q.disallowedMisc,m (q.taxes164-q.deductibleAboveLine),m (min q.taxes164 q.deductibleAboveLine),
   m (min q.interestForInvestment income.toNat),interest,signedLine p bond,interest,signedLine p income,
   m q.recoveredTax,m q.standardAndPersonalAndFiduciary,m q.reductionUnder68,baseLine special v.1,
   baseLine (special && q.spend.k == .circulation) v.1,baseLine (special && Alt.isResearch q.spend.k) v.1,
   baseLine special (Alt.lossYear165 v.2 q.lossIfCapitalized),
   baseLine special q.lossIfCapitalized,baseLine special v.2,
   taxLine (p && material) "Disapply the research adjustment for this activity.",
   baseLine (p && opt.isSome) iso.exerciseAddition ++ baseLine (p && opt.isSome) iso.heldAMTBasis ++
     missingEstimate (p && q.optionExercise.isSome && opt.isNone) "Check ISO status, vesting, dates and sales.",
   taxLine true "Subsection (c) repealed."]

def account56 (q : AlternativeAdjustments56) :=
  adjustmentsGeneral56 q ++ adjustmentsPerson56 q ++ minimumLossRows q.loss ++ minimumDwellingRows q.housing

def allowance56 : AlternativeAdjustments56 :=
  {asset := ⟨1998,true,false,false,false,false,false,3500,2400⟩,
   contract := Alt.firstPeriod false, spend := ⟨.researchDomestic,⟨2025,1,1⟩,30000,0,false,2025⟩,
   standardAndPersonalAndFiduciary := 15750}

theorem research_participation56 :
    let q := allowance56
    specialAllocation56 q ∧ (annualExpense56 q).1 = 3000 ∧
      ¬specialAllocation56 {q with spend := {q.spend with material := true}} := by decide +kernel

theorem minimum_refigures_all_bases (q : AlternativeAdjustments56) :
    (account56 q).length = 73 := by rfl

end TaxLaw.IncomeDeductionsLaw
