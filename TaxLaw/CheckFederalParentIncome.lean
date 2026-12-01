import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalFamilyRate
import TaxLaw.CheckFederalCapitalCharacter

namespace TaxLaw.CheckFederalParentIncome
open Lean StatutoryCheck

open CheckFederalChildIncome (Circumstances applies dates proportion)
open CheckFederalFamilyRate (ParentReturn Who rightYear)
open ChildRates (Items)

-- One Form 8814. Interest/other ordinary includes Alaska Permanent
-- Fund amounts. The taxable categories are mutually exclusive.
structure Request where
  facts : Circumstances
  items : Items
  exemptInterest : Nat
  interest57a5 : Nat
  gain28 : Nat
  gain25 : Nat
  gain1202 : Nat
  otherGrossIncome : Nat
  requiredToFile : Bool
  electionMade : Bool
  estimatesOrPriorCredit : Bool
  withholding : Bool
  deriving Repr, ToJson, FromJson

def applicable (r : Request) :=
  applies r.facts && r.electionMade && r.requiredToFile &&
  r.otherGrossIncome == 0 && r.items.total > 1350 && r.items.total < 13500 &&
  !r.estimatesOrPriorCredit && !r.withholding

def allowed (r : Request) : Prop :=
  CheckFederalChildIncome.minor r.facts ∧ r.requiredToFile = true ∧
    r.otherGrossIncome = 0 ∧ 1350 < r.items.total ∧ r.items.total < 10*1350 ∧
    r.estimatesOrPriorCredit = false ∧ r.withholding = false ∧ r.electionMade = true

theorem election_gates (r : Request) : applicable r = true ↔ allowed r := by
  simp [applicable,allowed,← CheckFederalChildIncome.eligibility]
  grind

structure Transfer where
  taxableBeforeParentExclusions : Items
  exemptInterestDollars : Nat
  preference57a5 : Nat
  gain28 : Nat
  gain25 : Nat
  subjectTo1202 : Nat
  addedTaxCents : Nat
  childHasNoGrossIncomeAndNo6012Filing : Bool
  deriving Repr, DecidableEq, ToJson

def move (r : Request) : Transfer :=
  let n := r.items.total
  let shift := ChildRates.shift r.items
  let prorate := fun amount => proportion amount shift.capitalGainDistributions r.items.capitalGainDistributions
  ⟨shift,r.exemptInterest,r.interest57a5,prorate r.gain28,prorate r.gain25,prorate r.gain1202,
    10*min 1350 (n-1350),true⟩

def incomeToParent (r : Request) : Transfer :=
  let n := r.items.total
  let parent := n-2700
  let d := ChildRates.part parent r.items.qualifiedDividends n
  let a := ChildRates.part parent r.items.capitalGainDistributions n
  let prorate := fun portion => proportion portion a r.items.capitalGainDistributions
  ⟨⟨parent-(d+a),d,a⟩,r.exemptInterest,r.interest57a5,prorate r.gain28,prorate r.gain25,prorate r.gain1202,
    (min n 2700-1350)*10,true⟩

theorem parental_receipts (r : Request) : move r = incomeToParent r := by
  simp only [move,ChildRates.shift,incomeToParent,Transfer.mk.injEq,Items.mk.injEq,true_and,and_true]
  omega

def supported (p : ParentReturn) (r : Request) :=
  dates r.facts && rightYear r.facts p && r.interest57a5 ≤ r.exemptInterest &&
    r.gain25+r.gain28+r.gain1202 ≤ r.items.capitalGainDistributions &&
    (move r).taxableBeforeParentExclusions.total == r.items.total-2700

-- Final amounts after §1202, loss netting and income-dependent
-- adjustments are prepared on the parent's return. For negative
-- line 15 before the increase, include the negative amount below.
structure Family where
  parents : CheckFederalFamilyRate.Parents
  claimant : Who
  elections : List Request
  changeInOtherTaxableItems : Int
  parentLedgerBeforeElections : CheckFederalCapitalCharacter.Ledger
  exclusion1202OfChildDistributions : Nat
  percentageLimited1202OfChildDistributions : Nat
  deriving Repr, ToJson, FromJson

def combined (kids : List Transfer) (get : Transfer → Nat) := (kids.map get).sum

def ledger (x : Family) (kids : List Transfer) :=
  let before := x.parentLedgerBeforeElections
  let gains := combined kids (fun k => k.taxableBeforeParentExclusions.capitalGainDistributions)
  {before with
    longBefore1059 := before.longBefore1059 + gains - x.exclusion1202OfChildDistributions,
    eligibleDepreciation1250Ex1231 := before.eligibleDepreciation1250Ex1231 + combined kids Transfer.gain25,
    percentageLimited1202 := before.percentageLimited1202 + x.percentageLimited1202OfChildDistributions,
    collectibles := .reportedLongTermItem .ric (combined kids Transfer.gain28) :: before.collectibles}

def includingDividends (m : CheckFederalRateBands.Mix) (kids : List Transfer) :=
  {m with qualifiedDividends := m.qualifiedDividends + combined kids (fun t => t.taxableBeforeParentExclusions.qualifiedDividends)}

structure Tax where
  electionsHonored : List Bool
  itemsByChild : List Transfer
  afterShifts : CheckFederalRateBands.Tax
  parentWith8814Dollars : Nat
  additionalPreference57a5 : Nat
  deriving Repr, DecidableEq, ToJson

def eligibleChildren (x : Family) := x.elections.filter applicable

def calculate (x : Family) (p : ParentReturn) : Tax :=
  let kids := (eligibleChildren x).map move
  let total := combined kids (fun k => k.taxableBeforeParentExclusions.total)
  let t := ((p.taxable : Int)+total-x.exclusion1202OfChildDistributions+x.changeInOtherTaxableItems).toNat
  let m := includingDividends (CheckFederalCapitalCharacter.character (ledger x kids)) kids
  let bill := CheckFederalRateBands.assess (.individual p.filing false) t m
  let extra := combined kids (fun k => (k.addedTaxCents+50)/100)
  ⟨x.elections.map applicable,kids,bill,bill.taxFormDollars+extra,combined kids Transfer.preference57a5⟩

noncomputable def withChildren (x : Family) (p : ParentReturn) : Tax :=
  let kids := (eligibleChildren x).map incomeToParent
  let total := combined kids (fun k => k.taxableBeforeParentExclusions.total)
  let before := x.changeInOtherTaxableItems + (p.taxable:Int)
  let gross := (total:Int)-x.exclusion1202OfChildDistributions
  let amounts := includingDividends (CheckFederalCapitalCharacter.sectionH (ledger x kids)) kids
  let result := CheckFederalRateBands.ruleH (.individual p.filing false) (before+gross).toNat amounts
  let surcharge := (kids.map (fun k => (k.addedTaxCents+50)/100)).sum
  ⟨x.elections.map applicable,kids,result,surcharge+result.taxFormDollars,(kids.map Transfer.preference57a5).sum⟩

theorem after_elections (x : Family) (p : ParentReturn) : calculate x p = withChildren x p := by
  have total (t g a s : Int) : t+g-a+s = s+t+(g-a) := by omega
  simp only [calculate,withChildren,funext parental_receipts,total,combined,
    CheckFederalCapitalCharacter.rate_characters,CheckFederalRateBands.smaller_amount,Nat.add_comm]

def evidence := "Confirm the proper electing parent, election records, itemized shares and compatible rounding"

def complete (x : Family) (p : ParentReturn) :=
  p.first.valid2025 && (eligibleChildren x).all (supported p) &&
    x.parentLedgerBeforeElections.dividends.all CheckFederalCapitalCharacter.documented &&
    x.exclusion1202OfChildDistributions + x.percentageLimited1202OfChildDistributions ≤
      combined ((eligibleChildren x).map move) Transfer.subjectTo1202

def missingAge (r : Request) :=
  r.electionMade && r.requiredToFile && r.otherGrossIncome == 0 && r.items.total > 1350 &&
    r.items.total < 13500 && !r.estimatesOrPriorCredit && !r.withholding && !dates r.facts

def run (x : Family) : Outcome Tax :=
  if x.elections.any missingAge then .needs evidence
  else if !x.elections.any applicable then .outside
  else match CheckFederalFamilyRate.select x.parents with
    | none => .needs evidence
    | some (w,p) => if w != x.claimant then .outside
        else if p.method != .standard then .needs CheckFederalFamilyRate.otherMethod
        else if complete x p then .special (calculate x p) else .needs evidence

def law (x : Family) (y : Outcome Tax) : Prop :=
  let good := ∃ r ∈ x.elections, allowed r
  let choice := CheckFederalFamilyRate.parentUnderG5 x.parents
  if x.elections.any missingAge then y = .needs evidence else
  (¬good ∧ y = .outside) ∨ (good ∧
    ((choice = none ∧ y = .needs evidence) ∨ ∃ w p, choice = some (w,p) ∧
     ((w ≠ x.claimant ∧ y = .outside) ∨
      (w = x.claimant ∧ (if p.method ≠ .standard then y = .needs CheckFederalFamilyRate.otherMethod
       else (complete x p = false ∧ y = .needs evidence) ∨
        (complete x p = true ∧ y = .special (withChildren x p)))))))

theorem parent_due (x : Family) (y : Outcome Tax) : run x = y ↔ law x y := by
  simp only [run,law,← CheckFederalFamilyRate.right_parent,← election_gates,← List.any_eq_true,← after_elections]
  cases x.elections.any missingAge <;> cases CheckFederalFamilyRate.select x.parents <;> simp <;> grind

def son : Request :=
  ⟨{CheckFederalChildIncome.college with earned911 := 0},⟨1000,3000,2000⟩,50,20,0,0,0,0,true,true,false,false⟩

def twoRequests : Family :=
  ⟨.joint CheckFederalFamilyRate.highIncomeParent,.joint,[son,{son with withholding := true}],0,{},0,0⟩

theorem separate_elections :
    (calculate twoRequests CheckFederalFamilyRate.highIncomeParent).electionsHonored = [true,false] ∧
    (calculate twoRequests CheckFederalFamilyRate.highIncomeParent).itemsByChild = [move son] ∧
    (calculate twoRequests CheckFederalFamilyRate.highIncomeParent).additionalPreference57a5 = 20 := by decide +kernel

theorem excluded_both_endpoints :
    applicable {son with items := ⟨1350,0,0⟩} = false ∧
    applicable {son with items := ⟨13500,0,0⟩} = false ∧
    move son = ⟨⟨550,1650,1100⟩,50,20,0,0,0,13500,true⟩ := by decide +kernel

end TaxLaw.CheckFederalParentIncome
