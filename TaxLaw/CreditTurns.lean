import TaxLaw.CreditCap
import TaxLaw.FederalRateYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure Turn where
  year : Nat
  code : String
  repealedIn : Option Nat := none
  former : Bool := false
  otherBelowAuthority : Bool := false
  carry : Bool := false
  refundable : Bool := false
  deriving Repr, ToJson, FromJson

-- The positions correspond to §17039(c)(1)(A)–(AI).
def exemptFromFloor (q : Turn) : List Bool :=
  let prior := fun code => q.former && q.code == code
  let cur := fun code => !q.former && q.code == code
  [prior "17052.2",
    prior "17052.4",
    prior "17052.5" && q.repealedIn == some 1987,
    prior "17052.5" && q.repealedIn == some 1994,
    cur "17052.12",
    prior "17052.13",
    prior "17052.15",
    cur "17052.25",
    cur "17053.5",
    prior "17053.8",
    prior "17053.10",
    prior "17053.11",
    prior "17053.17" && q.year ≥ 1994,
    prior "17053.33",
    prior "17053.34",
    prior "17053.49",
    prior "17053.70",
    prior "17053.74",
    cur "17054",
    cur "17054.5",
    cur "17054.7",
    prior "17057",
    cur "17058",
    cur "17059.2" && q.year ≥ 2014,
    cur "17061",
    cur "chapter12",
    cur "19002",
    prior "17053.86" && q.year ≥ 2014,
    cur "17053.87" && q.year ≥ 2017,
    cur "17052.10" && q.year ≥ 2021,
    cur "17053.98" && q.year ≥ 2020,
    cur "17053.98.1" && q.year ≥ 2025,
    cur "17039.5" && q.year ≥ 2027,
    cur "17052.11" && q.year ≥ 2026,
    cur "17053.40" && q.year ≥ 2026 && q.year < 2036]

def tmtMayBeCrossed (q : Turn) :=
  q.otherBelowAuthority || (exemptFromFloor q).any id

-- An exception overriding the ordinary order takes priority.
-- Use after confirming the claim (including an old carry) for this year.
def personalTurn (q : Turn) : Nat :=
  match q.code with
  | "17054" => 0
  | "17063" => 4
  | "chapter12" => 6
  | "17052.10" => if q.year ≥ 2022 then 7 else 5
  | "17052.11" => 8
  | "17053.98.1" => 10
  | "17039.5" => 11
  | "17061" | "19002" => 12
  | _ => if q.refundable then (if q.carry then 3 else 9)
         else if tmtMayBeCrossed q && q.year ≥ 2002 then 5 else if q.carry then 2 else 1

def availableTurn (q : Turn) :=
  match q.code with
  | "17052.10" => decide (q.year ≥ 2021)
  | "17052.11" => decide (q.year ≥ 2026)
  | "17039.5" => decide (q.year ≥ 2027)
  | "17053.98.1" => decide (q.year ≥ 2025)
  | _ => true

inductive SplitCosts where
  | personal
  | shared (own total : Nat)
  | partnership (written704 : Bool) (numerator denominator : Nat)
  | marriedSeparate (elected : Option Bool)
  deriving Repr, ToJson, FromJson

structure FinalPassYear where
  firstInoperativeYear : Nat
  eligibleFiscalEntity : Bool
  entityBeginsLastYear : Bool
  lastYearCredit : Bool
  firstOwnerYearAfter : Bool
  deriving Repr, ToJson, FromJson

structure CreditTurnFacts where
  turn : Turn
  eligibleCredit : Bool
  incomeTax : Nat
  lump : Nat
  exempt17054 : Nat
  excluded17560 : Nat
  earlierAfterExempt : Nat
  tentativeMinimum : Nat
  creditBeforeSplit : Nat
  costs : SplitCosts
  partnerLimit : Option Nat := none
  entityIncomeIncludedAndExcluded : Option (Nat × Nat) := none
  capUsedFromThisEntity : Nat := 0
  lastYear : Option FinalPassYear := none
  otherCarryOrPassageRule : Bool := false
  deriving Repr, ToJson, FromJson

def shareCredit (q : CreditTurnFacts) : Option Nat := do
  let n := q.creditBeforeSplit
  match q.costs with
  | .personal => return n
  | .shared own total =>
    guard (total > 0 && own ≤ total)
    return n*own/total
  | .partnership written a b =>
    guard (written && b > 0 && a ≤ b)
    let limit ← q.partnerLimit
    return min limit (n*a/b)
  | .marriedSeparate election => return match election with
    | none => n/2 | some true => n | some false => 0

def turnNet (x : CreditTurnFacts) :=
  Conform.individualNet x.incomeTax x.lump x.excluded17560 x.exempt17054

def afterEntityLimit (q : CreditTurnFacts) (share : Nat) : Nat :=
  match q.entityIncomeIncludedAndExcluded with
  | none => share
  | some (a,b) => min share (a-b-q.capUsedFromThisEntity)

def turnTax (q : CreditTurnFacts) (alloc : Nat) :=
  let net := turnNet q - q.earlierAfterExempt
  let room := if tmtMayBeCrossed q.turn then net else net - q.tentativeMinimum
  min room (afterEntityLimit q alloc)

theorem floor_and_entity_apply_together (q : CreditTurnFacts) (n : Nat)
    (regular : tmtMayBeCrossed q.turn = false)
    (a b : Nat) (e : q.entityIncomeIncludedAndExcluded = some (a,b)) :
    turnTax q n ≤ turnNet q - q.earlierAfterExempt - q.tentativeMinimum ∧
      turnTax q n ≤ a - b - q.capUsedFromThisEntity := by
  simp [turnTax,regular,afterEntityLimit,e]
  omega

def afterSunset (x : CreditTurnFacts) := x.lastYear.any fun p =>
  p.firstInoperativeYear ≥ 2002 && Conform.passedFinalYear x.otherCarryOrPassageRule
    p.eligibleFiscalEntity p.entityBeginsLastYear p.lastYearCredit p.firstOwnerYearAfter

def creditRankRows (x : CreditTurnFacts) : List EstimateLine :=
  let q := x.turn
  let elig := availableTurn q && (x.eligibleCredit || afterSunset x)
  let rank := personalTurn q
  let rankRow := fun n => numbers (elig && rank == n) n
  let result := shareCredit x
  let amount := result.getD 0
  let ok := elig && result.isSome && rank != 0
  let remaining := turnNet x - x.earlierAfterExempt
  let limited := afterEntityLimit x amount
  let due := turnTax x amount
  let business := ok && x.entityIncomeIncludedAndExcluded.isSome
  let exemptRow := fun (b : Bool) =>
    taxLine (elig && b) "Express statutory exception to the tentative minimum tax floor"
  let shared := match x.costs with | .shared .. => true | _ => false
  let part := match x.costs with | .partnership .. => true | _ => false
  let spouse := match x.costs with | .marriedSeparate .. => true | _ => false
  let allocation := fun (condition : Bool) =>
    baseLine (elig && condition && result.isSome) amount ++
      missingEstimate (elig && condition && result.isNone) "Verify cost ratios, partner limit and written section 704 allocation"
  let operative := fun (first : Nat) s => taxLine (q.year ≥ first) s
  [baseLine true (turnNet x) ++ baseLine ok due ++
     taxLine (elig && q.refundable) "Excess refund governed separately by the authorizing section",
   rankRow 1,rankRow 2,rankRow 3,rankRow 4,
   numbers (elig && rank == 5 && q.year ≥ 2002 && q.year < 2022) 5,
   numbers (elig && rank == 5 && q.year ≥ 2022) 5,
   rankRow 6,rankRow 7,rankRow 8,rankRow 9,rankRow 10,rankRow 11,rankRow 12,
   taxLine elig "Apply FTB order within class",
   taxUnless elig (tmtMayBeCrossed q) "Preserve tentative minimum tax"] ++
  (exemptFromFloor q).map exemptRow ++
  [baseLine (ok && q.carry) (min limited remaining-due),
   taxUnless (elig && q.carry && q.former) x.otherCarryOrPassageRule "Preserve pre-repeal carry provisions",
   allocation shared, allocation part, allocation spouse,
   taxLine (elig && part) "Apply credit and expense limits at partnership and partner levels",
   taxLine business "Combine same disregarded entity credits and carries",
   baseLine business limited, baseLine (business && q.carry) (amount-limited),
   taxLine (afterSunset x) "Allow in first owner year despite repeal",
   taxLine (x.lastYear.any fun p => p.eligibleFiscalEntity && p.entityBeginsLastYear && p.lastYearCredit)
     "Eligible section 18566 fiscal-year partnership or S corporation",
   taxLine (x.lastYear.any fun p => p.firstInoperativeYear ≥ 2002) "Within last-year transition",
   operative 2021 "Chapter 3 of 2022",operative 2022 "Subdivisions (a), (e), (h)",operative 2021 "Subdivision (c)",
   operative 2020 "Chapter 56 of 2023",operative 2025 "Order paragraphs (3), (5), (9)",
   operative 2020 "Production (AE)",operative 2025 "Production (AF)"]

def electionStep (year : Nat) (code : String) : CreditTurnFacts :=
  {turn := {year,code,carry := true}, eligibleCredit := true, incomeTax := 5500,
   exempt17054 := 306, excluded17560 := 0, lump := 132, earlierAfterExempt := 800,
   tentativeMinimum := 3700, creditBeforeSplit := 5400, costs := .personal,
   entityIncomeIncludedAndExcluded := some (6200,3100), capUsedFromThisEntity := 500}

theorem pte_changes_position :
    [2021,2022,2025].map (fun y => personalTurn (electionStep y "17052.10").turn) = [5,7,7] ∧
    personalTurn (electionStep 2026 "17052.11").turn = 8 ∧
    turnTax (electionStep 2025 "17052.10") 5400 = 2600 ∧
    turnTax (electionStep 2025 "ordinary") 5400 = 826 := by decide +kernel

structure EarlyClaims where
  year : Nat
  trade : Int
  rent : Int
  farming : Int
  initiallyNet : Nat
  allowableBySection : List (String × Nat)
  deriving Repr, ToJson, FromJson

def oldBusiness (x : EarlyClaims) := x.trade + x.rent + x.farming
def oldAmount (x : EarlyClaims) (test : String → Bool) :=
  ((x.allowableBySection.filter (fun q => test q.1)).map Prod.snd).sum

def earlyCeiling (x : EarlyClaims) : Conform.Capped :=
  let exempt := (Conform.exceptions false .oldHalf).contains
  let exclude := min x.initiallyNet (oldAmount x exempt)
  let includeAmt := oldAmount x (fun s => !exempt s)
  Conform.capped ⟨x.year,false,oldBusiness x,
    [⟨x.initiallyNet,includeAmt,min (x.initiallyNet-exclude) includeAmt⟩],exclude,true⟩

def oldCreditRows (x : EarlyClaims) : List EstimateLine :=
  let applies := Conform.era x.year == .oldHalf
  let exception : Bool := oldBusiness x < 500000
  let on := applies && !exception
  let a := earlyCeiling x
  let exempt := fun k => baseLine on (oldAmount x (· == k))
  let item := fun value => [clause applies False (Effect.signedDollars value)]
  [[clause applies exception (.dollars a.current)], baseLine on a.available,
   exempt "17052.6",exempt "17052.25",exempt "17053.5",exempt "17053.80",exempt "17054",exempt "17054.5",
   exempt "17054.7",exempt "17061", [clause on False (.fractionalDollars x.initiallyNet 2)],
   baseLine on a.solelyBecauseOfCap,numbers (on && a.solelyBecauseOfCap>0) 1,
   taxLine on "Apply subdivision (b) credits first",taxLine (applies && exception) "Small net business income exception",
   item x.trade,item x.rent,item x.farming]

def recentBusiness (farm : Int) : EarlyClaims :=
  ⟨2008,483000,14000,farm,42000,[("17052.25",1200),("17052.12",28000)]⟩

theorem business_half_year :
    (earlyCeiling (recentBusiness 2999)).current = 28000 ∧
    (earlyCeiling (recentBusiness 3000)).current = 19800 ∧
    (earlyCeiling (recentBusiness 3000)).solelyBecauseOfCap = 8200 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
