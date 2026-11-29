import TaxLaw.PriorityEntity
namespace TaxLaw.Priority
open Lean
open Quoted

open California.Enterprise
deriving instance Lean.FromJson,Lean.ToJson,Repr for SmallFirm.Subsidiary

-- Conditional 100S subcalculation. The covered parent's allocated
-- income includes each QSub once. A nonunitary division requires
-- its own apportionment first. An invalid election must NOT simply be
-- dropped from a merged return. One eligible, unexpired 2019-24 NOL
-- lot. Special taxes and multi-lot ordering require other schedules.
structure Parent where
  activities : Corp.Activities
  afterStateSourcingBeforeNOL : Nat
  financial : Bool
  creditAfterEntityLimit : Nat
  sourceYear : Nat
  lossInSYear : Bool
  unusedForRegularIncome : Nat
  disasterLoss : Bool
  alreadyExtendedUnder24416_24 : Bool
  subsidiaries : List (Nat × SmallFirm.Subsidiary)
  itemsIncomeAndNexusIncludeSubsOnce : Bool
  ordinary100SOnlyAndLossEligibilityVerified : Bool
  deriving FromJson,ToJson,Repr

def assessment (s : Parent) : Loss.Assessment :=
  let income := s.afterStateSourcingBeforeNOL
  ⟨2025,s.sourceYear,⟨true,income,0,false,false⟩,min s.unusedForRegularIncome income,s.disasterLoss,false⟩

def eligibleNol (s : Parent) := sOperating s.lossInSYear (assessment s)
def countSubs (s : Parent) :=
  (s.subsidiaries.filter (fun a => SmallFirm.ignored a.2 && a.2.incorporatedQualifiedOrActiveHere)).length

def return100S (s : Parent) (d : Bool) : SCorporation :=
  { financial := s.financial, status := Corp.status s.activities d
    incomeBeforeSpecialDeduction := (s.afterStateSourcingBeforeNOL : Int)-(eligibleNol s).1
    taxableQSubs := countSubs s, allowedEntityCredits := s.creditAfterEntityLimit }

structure Bill where
  takenForRegularSIncome : Nat
  unusedRegularLot : Nat
  newExtensionYears : Nat
  coveredQSubs : Nat
  qsubTax : Nat
  minimumParent : Int
  afterCreditsWithSubs : Int
  deriving ToJson,Repr,DecidableEq

def bill (s : Parent) (d : Bool) : Bill :=
  let v := eligibleNol s
  let r := return100S s d
  ⟨v.1,s.unusedForRegularIncome-v.1,if s.alreadyExtendedUnder24416_24 then 0 else v.2,
    countSubs s,800*countSubs s,minimum r.status,sCorporate r⟩

def inScope (s : Parent) :=
  let ids := s.subsidiaries.map Prod.fst
  s.itemsIncomeAndNexusIncludeSubsOnce && s.ordinary100SOnlyAndLossEligibilityVerified &&
    2019 ≤ s.sourceYear && s.sourceYear < 2025 && ids.eraseDups.length == ids.length &&
    s.subsidiaries.all (fun p => SmallFirm.ignored p.2) &&
    0 < s.activities.daysInYear && s.activities.daysInYear ≤ 365 && !Corp.shortYear s.activities

def parent (s : Parent) : Except String Bill :=
  if !inScope s then .error "Check the S parent, QSub elections, apportioned values, unique IDs and the unexpired eligible 2019-24 loss. Ordinary 100S only."
  else match Corp.nexus s.activities with
    | none => .error "Invalid parent nexus factors"
    | some d => .ok (bill s d)

theorem where_deductible (s : Parent) :
    (eligibleNol s).1 = if s.lossInSYear ∧ (s.afterStateSourcingBeforeNOL < 1000000 ∨ s.disasterLoss)
      then min s.afterStateSourcingBeforeNOL s.unusedForRegularIncome else 0 := by
  simp [eligibleNol,sOperating,assessment,Loss.yearsAndEffect,Loss.denial,Loss.blocked,Loss.jointTest]
  grind

theorem never_credit_qsubs (s : Parent) (d : Bool) :
    (bill s d).minimumParent+(bill s d).qsubTax ≤ (bill s d).afterCreditsWithSubs ∧
    (bill s d).takenForRegularSIncome + (bill s d).unusedRegularLot = s.unusedForRegularIncome := by
  constructor
  · simp only [bill,return100S,sCorporate,Option.map_none,Option.getD_none,California.portion,California.nearest]
    omega
  · simp only [bill,where_deductible]; split <;> omega

def ordinaryParent (income credits : Nat) (first sLoss : Bool) : Parent :=
  ⟨{Cases.regularCA with firstTaxableYearAfterSOS := first},income,false,credits,
   2024,sLoss,(if first then 0 else 200000),false,false,[(1,⟨10000,true,true,true⟩)],true,true⟩
end TaxLaw.Priority
