import TaxLaw.ComponentCarryBook

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ExpenseLaw (Baskets CreditSet IncomeLimit limit38)
open ReturnsAndCollectionLaw (permits resolve prescribed_effect)

/-- §38(c)(6). The controlled-group shares and pre-1990 §46 share
    are supplied after applying the prescribed allocation rules. -/
inductive Threshold where
  | standard
  | separate (spouseHasCarryOrCurrent : Bool)
  | group (thisMember otherMembers : Nat)
  | former46 (ratableShare : Nat)
  | estate (notAllocated totalIncome : Nat)
  deriving Repr, ToJson, FromJson

def thresholdAmount : Threshold → Option Nat
  | .standard => some 25000
  | .separate b => some (ExpenseLaw.splitThreshold (true,b))
  | .group a others => if a+others == 25000 then some a else none
  | .former46 a => if a ≤ 25000 then some a else none
  | .estate n total => if 0 < total && n ≤ total then some (DRD.ratio n total 25000) else none

structure CreditRegister where
  corporation : Bool
  adjustment : Threshold
  regularTax : Nat
  tax55 : Nat
  subpartsAB : Nat
  tentativeMinimum : Nat
  returns : CreditSchedule
  deriving Repr, ToJson, FromJson

def registerLimit (x : CreditRegister) (allowance : Nat) : IncomeLimit :=
  ⟨x.corporation,x.regularTax-x.subpartsAB,x.regularTax+x.tax55-x.subpartsAB,
   x.tentativeMinimum,allowance⟩
def limitFromReturn (x : CreditRegister) : Option IncomeLimit := do
  let allowance ← thresholdAmount x.adjustment
  guard (x.subpartsAB ≤ x.regularTax+x.tax55)
  match x.adjustment with
  | .separate _ | .estate _ _ => guard (!x.corporation)
  | .group _ _ => guard x.corporation
  | _ => pure ()
  return registerLimit x allowance

def reportedCredits (x : CreditRegister) : Option BusinessLedger := do
  claimLedger (← limitFromReturn x) x.returns

def limitRows (x : CreditRegister) : CreditRows :=
  let receipt := reportedCredits x
  let ok := receipt.isSome
  let l := (limitFromReturn x).getD (registerLimit x 0)
  let books := receipt.getD ⟨⟨0,0,0⟩,⟨0,0,0⟩,[],0,0,0⟩
  let items := books.accounts.map (·.thisYear.lot)
  let total := fun (p : CreditLot → Bool) => lotTotal (items.filter p)
  let current := total (·.origin == 2025)
  let line := fun (c : CreditSection) =>
    let n := total (fun r => r.component == c && r.origin == 2025)
    [money (ok && n > 0) n]
  let group := fun (p : CreditLot → Bool) => [money (ok && items.any p) (total p)]
  let specified := fun (c : CreditSection) =>
    group (fun r => r.component == c && setFor r == .specified)
  let research := fun (e : ResearchEntity) => group (fun r =>
    r.component == .c41 && r.researchEntity == e && setFor r == .specified)
  let individual := ok && !x.corporation
  let us := ok && x.corporation
  let zone := ok && books.claimed.empowermentZone > 0
  let special := ok && books.claimed.specified > 0
  let split := match x.adjustment with | .separate _ => true | _ => false
  let apportioned := match x.adjustment with | .group _ _ => true | _ => false
  let old := match x.adjustment with | .former46 _ => true | _ => false
  let estate := match x.adjustment with | .estate _ _ => true | _ => false
  [[money ok (basketTotal books.used),requireReview (!ok)
      "Verify tax bases, first eligible years, component classifications and the required carryback years."],
   [money ok (total (·.origin < 2025))],
   [money ok current],
   [money ok (total (·.origin > 2025))],
   [money ok current,note ok "Current Form 3800 credits before the Part II limit."],
   group (fun r => r.origin == 2025 && priority38 r.component ≤ 7),
   line .c51,
   line .c40,
   line .c41,
   line .c42,
   line .c43,
   line .c44,
   line .c45,
   line .c1396,
   line .c45A,
   line .c45B,
   line .c45C,
   line .c45D,
   line .c45E,
   line .c45F,
   line .c45G,
   line .c40A,
   line .c45H,
   line .c45I,
   line .c5011,
   line .c45J,
   line .c45K,
   line .c45L,
   line .c30B,
   line .c30C,
   line .c45N,
   line .c45O,
   line .c45P,
   line .c45Q,
   line .c30D,
   line .c45R,
   line .c45S,
   line .c45T,
   line .c45U,
   line .c40B,
   line .c45V,
   line .c45W,
   line .c45X,
   line .c45Y,
   line .c45Z,
   line .c45AA,
   [money individual (limit38 l .ordinary)],
   [money individual l.tentativeMinimum],
   [money individual (DRD.ratio 1 4 (l.netRegularTax-l.allocated25k))],
   [money ok l.netIncomeTax,money ok l.netRegularTax,note ok "Net income tax, then net regular tax."],
   [money zone books.used.empowermentZone],
   [note zone "Track separately for §38 and §39."],
   [money zone (limit38 l .empowermentZone)],
   [money (zone && individual) (ExpenseLaw.effectiveTMT l .empowermentZone)],
   [money zone (limit38 l .empowermentZone - books.used.ordinary)],
   group (·.component == .c1396),
   [note true "Former §38(c)(3) repealed."],
   [money special books.used.specified],
   [note special "Apply §38 and §39 separately to specified credits."],
   [money special (limit38 l .specified)],
   [money (special && individual) 0],
   [money special (limit38 l .specified - books.used.ordinary - books.used.empowermentZone)],
   [money special books.claimed.specified],
   specified .c40,
   specified .c41,
   specified .c42,
   group (fun r => r.component == .c45 && !r.indianCoal && specified45 r),
   group (fun r => r.component == .c45 && !r.indianCoal && afterService r 20041022),
   group (fun r => r.component == .c45 && !r.indianCoal && firstFourYears r),
   group (fun r => r.component == .c45 && r.indianCoal),
   specified .c45B, specified .c45G, specified .c45R, specified .c45S,
   specified .c48, specified .c47, specified .c51,
   specified .c41,
   group (fun r => r.component == .c41 && setFor r == .specified &&
     (r.researchEntity == .privateCorporation || r.researchEntity == .sCorporation)),
   research .partnership,
   research .proprietor,
   [note (ok && items.any (·.component == .c41))
      "Compare preceding three-year gross receipts after §448 aggregation and annualization with $50 million."],
   group (fun r => r.component == .c41 && researchOwnerRequired r && setFor r == .specified),
   [money (ok && split) l.allocated25k],
   [money (ok && apportioned) l.allocated25k],
   [money (ok && old) l.allocated25k],
   [money (ok && estate) l.allocated25k],
   [money us (limit38 l .ordinary)],
   [money us (DRD.ratio 1 4 (l.netIncomeTax-l.allocated25k))],
   [money (us && zone) (limit38 l .ordinary - books.used.ordinary)],
   [money (us && special) (limit38 l .ordinary - books.used.ordinary - books.used.empowermentZone)],
   [countWhen ok books.accounts.length],
   [note ok "Apply oldest carryforwards, current credits and then carrybacks. Use §38(b) order within each set and year."],
   [note ok "Within the investment credit, apply the §46 order for the year of use."]]

def registerSample : CreditRegister :=
  let prior := {currentLot .c45R 10000 with origin := 2023, firstCarryYear := 2022}
  let q := CreditSchedule.mk [.shop (seasonalShop 120)] [prior] [] true
  ⟨false,.separate true,17500,3000,500,20000,q⟩

theorem older_credit_uses_limit_first :
    (reportedCredits registerSample).map (fun r =>
      (r.used.specified,r.accounts.map (·.thisYear.applied))) = some (18875,[10000,8875]) ∧
    thresholdAmount (.separate false) = some 25000 ∧ thresholdAmount (.group 12000 14000) = none := by
  decide +kernel

inductive GeneralLimitQuestion where
  | computedLedger (facts : CreditRegister)
  deriving Repr, ToJson, FromJson

def generalLedgerPlan : GeneralLimitQuestion → Plan CreditEffect
  | .computedLedger x => ⟨"US:38",limitRows x⟩

abbrev earnedLimitsRule := readPlan generalLedgerPlan
theorem earnedLimits_cases (k : String) (x : GeneralLimitQuestion) (v : Judgments CreditEffect) :
    resolve (earnedLimitsRule k) x = some v ↔ permits (earnedLimitsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
