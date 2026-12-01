import TaxLaw.StatutoryCheck
import TaxLaw.SmallStock
import TaxLaw.Procedure

namespace TaxLaw.CheckFederalIssuer
open Lean StatutoryCheck

open California (Date)
open QSBS (Issuer Acquisition Business AssetPeriod Purchase Totals)

-- Enter votes and value over a common denominator. The path
-- represents parent links after §1563 aggregation and attribution.
structure Stake where
  votes : Nat
  value : Nat
  denominator : Nat
  deriving Repr, ToJson, FromJson

def Stake.valid (s : Stake) := s.denominator > 0 && max s.votes s.value ≤ s.denominator
def control (s : Stake) := decide (2*max s.votes s.value > s.denominator)

theorem parent_link (s : Stake) :
    control s = true ↔ 100*s.votes > 50*s.denominator ∨ 100*s.value > 50*s.denominator := by
  simp only [control,decide_eq_true_eq]
  omega

-- A controlled group is one corporation for §1202(d). Separate
-- predecessor history is included in the pre-issue observations.
structure Member where
  parentLinks : List Stake
  cashCents : Nat
  adjustedOrdinaryPropertyCents : Nat
  contributedInitialFairValueCents : Nat
  changesToContributedCents : Int
  deriving Repr, ToJson, FromJson

def Member.valid (m : Member) :=
  m.parentLinks.all Stake.valid && (m.contributedInitialFairValueCents : Int) + m.changesToContributedCents ≥ 0

def memberGross (m : Member) :=
  if m.parentLinks.all control then m.cashCents + m.adjustedOrdinaryPropertyCents +
    ((m.contributedInitialFairValueCents : Int) + m.changesToContributedCents).toNat else 0

def gross (ms : List Member) := (ms.map memberGross).sum

inductive Use where
  | ordinaryActivity (b : Business)
  | startup195 (future : Business)
  | research174or174A (future : Business)
  | inHouse41 (future : Business)
  | software543
  | reasonablyNecessaryWorkingCapital
  | investmentForResearchOrWorkingCapitalWithinTwoYears
  | nonSubsidiaryStockOrSecurities
  | idleDealingOrRentalRealty
  | other
  deriving Repr, ToJson, FromJson

inductive Class where
  | productive | reserve | otherCorporateSecurities | inactiveRealEstate | none
  deriving Repr, DecidableEq

def classify : Use → Class
  | .ordinaryActivity t | .startup195 t | .research174or174A t | .inHouse41 t =>
      if t == .other then .productive else .none
  | .software543 => .productive
  | .reasonablyNecessaryWorkingCapital | .investmentForResearchOrWorkingCapitalWithinTwoYears => .reserve
  | .nonSubsidiaryStockOrSecurities => .otherCorporateSecurities
  | .idleDealingOrRentalRealty => .inactiveRealEstate
  | .other => .none

structure Holding where
  stake : Stake
  parentStockAndDebt : List (Use × Nat)
  ratableAssets : List (Use × Nat)
  deriving Repr, ToJson, FromJson

def lookThrough (h : Holding) :=
  if control h.stake then h.ratableAssets else h.parentStockAndDebt

-- Each observation starts when the preceding one ends. Values are
-- disjoint. The first observation starts at the tested holding date.
structure Period where
  through : Date
  issuerType : Issuer
  licensedHistorical301d : Bool
  corporateFormation : Date
  otherAssets : List (Use × Nat)
  holdings : List Holding
  liabilities : Nat
  deriving Repr, ToJson, FromJson

def activities (p : Period) (when : Date) : AssetPeriod :=
  let xs := p.otherAssets ++ p.holdings.flatMap lookThrough
  let value := fun k => ((xs.filter (fun x => classify x.1 == k)).map Prod.snd).sum
  ⟨p.issuerType,p.licensedHistorical301d,(xs.map Prod.snd).sum,p.liabilities,
    [(.other,value .productive)],value .reserve,
    when.stamp ≥ (ISO.afterMonths p.corporateFormation 24).stamp,
    value .otherCorporateSecurities,value .inactiveRealEstate⟩

-- After two years the assets outside the working-capital exception
-- must themselves account for at least 30% of total asset value.
def operating (p : AssetPeriod) : Prop :=
  p.type = .domesticC ∧ (p.specializedSBIC = true ∨
    (p.total > 0 ∧ 100*(QSBS.activeAmount p + p.workingCapital) ≥ 80*p.total ∧
    (p.atLeastTwoYearsOld = true → 100*QSBS.activeAmount p ≥ 30*p.total) ∧
    100*p.portfolioNonSubsidiaries ≤ 10*(p.total-p.liabilities) ∧
    100*p.inactiveRealEstate ≤ 10*p.total))

theorem operation_exact (p : AssetPeriod) : QSBS.active p = true ↔ operating p := by
  rcases p with ⟨k,l,a,b,ops,c,d,e,f⟩
  cases d <;> simp [QSBS.active,QSBS.working,operating] <;> grind

-- Recording each side of a change at age two avoids treating a
-- passing first year and a failing third year as one constant period.
def states (first last : Date) : List Period → Option (List AssetPeriod)
  | [] => none
  | p :: ps => do
    guard (p.through.valid && p.corporateFormation.valid && p.corporateFormation.stamp ≤ first.stamp &&
      first.stamp ≤ p.through.stamp && p.holdings.all (fun h => h.stake.valid))
    let lastTested := if last.stamp ≤ p.through.stamp then last else p.through
    let tail ← if lastTested.stamp == last.stamp then some [] else states (California.Statute.tomorrow lastTested) last ps
    return activities p first :: activities p lastTested :: tail

structure BusinessRecord where
  date : Date
  domestic : Bool
  cCorporation : Bool
  agreesToReports : Bool
  beforeIncludingPredecessors : List (List Member)
  immediatelyAfter : List Member
  deriving Repr, ToJson, FromJson

def BusinessRecord.valid (b : BusinessRecord) :=
  b.date.valid && !b.immediatelyAfter.isEmpty && b.immediatelyAfter.all Member.valid &&
    b.beforeIncludingPredecessors.all (fun a => a.all Member.valid)

def small (b : BusinessRecord) :=
  let limit := 100*QSBS.assetsLimit b.date
  b.domestic && b.cCorporation && b.agreesToReports &&
    (b.immediatelyAfter :: b.beforeIncludingPredecessors).all (fun a => gross a ≤ limit)

def smallAtDate (b : BusinessRecord) : Prop :=
  b.domestic = true ∧ b.cCorporation = true ∧ b.agreesToReports = true ∧
    ∀ ms, (ms = b.immediatelyAfter ∨ ms ∈ b.beforeIncludingPredecessors) →
      (gross ms ≤ 5000000000 ∨ (20250704 < b.date.stamp ∧ gross ms ≤ 7500000000))

theorem size_uses_issue_date (b : BusinessRecord) : small b = true ↔ smallAtDate b := by
  have amount (a : List Member) : gross a ≤ 100*QSBS.assetsLimit b.date ↔
      gross a ≤ 5000000000 ∨ (20250704 < b.date.stamp ∧ gross a ≤ 7500000000) := by
    unfold QSBS.assetsLimit
    split <;> omega
  simp only [small,smallAtDate,List.all_eq_true,List.mem_cons,amount,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

def purchaseValid (p : Purchase) :=
  p.day.valid && p.allOutstandingValueBefore > 0 && p.value ≤ p.allOutstandingValueBefore &&
    (!p.related || (p.relatedHoldingsBefore > 0 && p.value ≤ p.relatedHoldingsBefore &&
      p.relatedHoldingsBefore ≤ p.allOutstandingValueBefore)) &&
    match p.reason with
    | .death d _ => d.valid
    | _ => true

-- Calendar months end on the last available day when the initial
-- day number does not occur in the anniversary month.
def countable (p : Purchase) :=
  match p.reason with
  | .death d true => !(p.day.stamp ≥ d.stamp && p.day.stamp ≤ (Procedure.months d 45).stamp)
  | _ => true

theorem december_death :
    countable ⟨⟨2025,9,30⟩,1,1,false,10,0,.death ⟨2021,12,31⟩ true⟩ = false ∧
    countable ⟨⟨2025,10,1⟩,1,1,false,10,0,.death ⟨2021,12,31⟩ true⟩ = true := by decide +kernel

-- Include §304(a) deemed purchases as deemed distribution amounts.
-- Unlike the old whole-dollar entry, amounts here are in cents.
def blocked (a b : Totals) (opening : Nat) :=
  (a.paid > 1000000 && 50*a.num > a.den) ||
    (b.paid > 1000000 && 50*b.num > b.den && 20*b.value > opening)

def redemptionException (a b : Totals) (opening : Nat) : Prop :=
  (a.paid ≤ 1000000 ∨ 100*a.num ≤ 2*a.den) ∧
    (b.paid ≤ 1000000 ∨ 100*b.num ≤ 2*b.den ∨ 100*b.value ≤ 5*opening)

theorem thresholds (a b : Totals) (opening : Nat) :
    blocked a b opening = false ↔ redemptionException a b opening := by
  simp [blocked,redemptionException]
  omega

structure Issuance where
  corporation : BusinessRecord
  origin : Acquisition
  openingOutstandingValueCents : Nat
  purchases : List Purchase
  periods : List Period
  mixedPeriodDetermination : Option Bool
  deriving Repr, ToJson, FromJson

def original (q : Issuance) :=
  let d := q.corporation.date
  d.stamp > 19930810 && small q.corporation &&
    (q.origin == .money || q.origin == .nonStockProperty || q.origin == .services) &&
    !blocked (QSBS.aggregate d true (q.purchases.filter countable)) (QSBS.aggregate d false (q.purchases.filter countable))
      q.openingOutstandingValueCents

def originalStock (q : Issuance) : Prop :=
  q.origin ∈ [Acquisition.money,.nonStockProperty,.services] ∧ 19930810 < q.corporation.date.stamp ∧
    smallAtDate q.corporation ∧
    redemptionException (QSBS.aggregate q.corporation.date true (q.purchases.filter countable))
      (QSBS.aggregate q.corporation.date false (q.purchases.filter countable)) q.openingOutstandingValueCents

theorem origin_and_buybacks (q : Issuance) : original q = true ↔ originalStock q := by
  simp [original,originalStock,size_uses_issue_date,thresholds]
  grind

-- Congress supplied no numerical fraction for substantially all.
-- A mixed record requires that specific determination. A consistent
-- record needs no judgment about a materiality threshold.
def periodsTest (xs : List AssetPeriod) (mixed : Option Bool) :=
  if xs.all QSBS.active then some true else if xs.any QSBS.active then mixed else some false

noncomputable def substantial (xs : List AssetPeriod) (mixed : Option Bool) : Option Bool := by
  classical
  exact if ∀ p ∈ xs, operating p then some true
    else if ∀ p ∈ xs, ¬operating p then some false else mixed

theorem substantial_intervals (ps : List AssetPeriod) (m : Option Bool) :
    periodsTest ps m = substantial ps m := by
  classical
  have noneOp : (∀ p ∈ ps, ¬operating p) ↔ ¬∃ p ∈ ps, operating p := by simp
  simp only [periodsTest,substantial,List.all_eq_true,List.any_eq_true,operation_exact,noneOp,ite_not]

def issueFacts (q : Issuance) (last : Date) :=
  q.corporation.valid && last.valid && q.corporation.date.stamp ≤ last.stamp &&
    q.purchases.all purchaseValid

def test (q : Issuance) (last : Date) : Option Bool :=
  if !issueFacts q last then none else if !original q then some false
  else (states q.corporation.date last q.periods).bind (fun ps => periodsTest ps q.mixedPeriodDetermination)

noncomputable def eligibility (q : Issuance) (last : Date) : Option Bool := by
  classical
  exact if issueFacts q last then
    if originalStock q then (states q.corporation.date last q.periods).bind
      (fun ps => substantial ps q.mixedPeriodDetermination)
    else some false
  else none

theorem qualification (q : Issuance) (last : Date) : test q last = eligibility q last := by
  classical
  simp only [test,eligibility,substantial_intervals,← origin_and_buybacks]
  grind

def founderIssue : Issuance :=
  ⟨⟨⟨2015,12,1⟩,true,true,true,[],[⟨[],10000000,30000,0,0⟩]⟩,.money,0,[],
    [⟨⟨2025,12,31⟩,.domesticC,false,⟨2015,12,1⟩,
      [(.research174or174A .other,36000),(.reasonablyNecessaryWorkingCapital,54000)],[],0⟩],none⟩

theorem asset_and_working_edges :
    small {founderIssue.corporation with
      date := ⟨2025,7,4⟩, immediatelyAfter := [⟨[],5000000001,0,0,0⟩]} = false ∧
    small {founderIssue.corporation with
      date := ⟨2025,7,5⟩, immediatelyAfter := [⟨[],7500000000,0,0,0⟩]} = true ∧
    test founderIssue ⟨2025,7,5⟩ = some true ∧
    control ⟨50,50,100⟩ = false := by decide +kernel

end TaxLaw.CheckFederalIssuer
