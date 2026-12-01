import TaxLaw.StatutoryCheck
import TaxLaw.Investment

namespace TaxLaw.CheckFederalInvestment
open Lean StatutoryCheck

open TaxCode.Individual (Filing)
open Investment (Entry Source)

/-- Recognized amounts are in cents after chapter 1 and NIIT loss limits.
    Boolean taxed1401b is per income item. The trader deduction
    remaining after §1.1411-9(b) is entered with allocable deductions. -/
def contractShare (recognized deemed : Int) : Int :=
  (min recognized.toNat deemed.toNat : Nat) - (min (-recognized).toNat (-deemed).toNat : Int)

theorem same_sign_limit (r d : Int) : Investment.lookThrough r d = contractShare r d := by
  unfold Investment.lookThrough contractShare
  split <;> omega

def coveredReturns (s : Source) := [Source.investment,.workingCapital,.passive469,.trading475].contains s

/-- Positive classification list. Exclude distributions under each of
    the six plans and exclude each item already in the §1401(b) base. -/
def statuteItem (e : Entry) : Int :=
  match e.item with
  | .receipt _ n src => if coveredReturns src && !e.taxed1401b then n else 0
  | .business n src =>
    if [Source.passive469,.trading475].contains src && !e.taxed1401b then n else 0
  | .disposition signed src => if coveredReturns src && !e.taxed1401b then signed else 0
  | .activeInterest recognized deemed =>
    if !e.taxed1401b then contractShare recognized deemed else 0
  | .distribution .. => 0

theorem item_exact (e : Entry) : Investment.income e = statuteItem e := by
  rcases e with ⟨i,b⟩
  cases i with
  | receipt _ _ s | business _ s | disposition _ s =>
    cases s <;> cases b <;> rfl
  | activeInterest g s => cases b <;> simp [Investment.income,Investment.includible,statuteItem,same_sign_limit]
  | distribution _ _ => cases b <;> rfl

/-- Primary method in proposed §1.1411-7(b). The list contains the
    seller's share of gain or loss on each activity at pre-sale FMV. -/
structure ActiveSale where
  recognized : Int
  deemedByActivity : List (Source × Int)
  basisAdjustment1411_10 : Int := 0
  deriving Repr, ToJson, FromJson

def activeSale (a : ActiveSale) : Int :=
  let deemed := (a.deemedByActivity.map fun (src,v) =>
    Investment.includible (.disposition v src)).sum
  Investment.lookThrough a.recognized deemed + a.basisAdjustment1411_10

def statuteSale (a : ActiveSale) : Int :=
  let relevant := a.deemedByActivity.filter fun p => coveredReturns p.1
  contractShare a.recognized (relevant.map Prod.snd).sum + a.basisAdjustment1411_10

theorem active_sale_exact (a : ActiveSale) : activeSale a = statuteSale a := by
  have h (ps : List (Source × Int)) :
      (ps.map fun (s,v) => Investment.includible (.disposition v s)).sum =
        ((ps.filter fun p => coveredReturns p.1).map Prod.snd).sum := by
    induction ps with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨s,v⟩
      simp only [List.map_cons,List.sum_cons,List.filter_cons,ih]
      cases s <;> simp [Investment.includible,coveredReturns]
  simp only [activeSale,statuteSale,h,same_sign_limit]

structure Items where
  ordinary : Investment.Ledger
  activeSales : List ActiveSale := []
  cfcPficIncomeAdjustment : Int := 0
  deriving Repr, ToJson, FromJson

def net (x : Items) :=
  ((x.ordinary.entries.map Investment.income).sum + (x.activeSales.map activeSale).sum +
    x.cfcPficIncomeAdjustment - x.ordinary.allowedAllocable).toNat

def statuteNet (x : Items) :=
  let gains := x.cfcPficIncomeAdjustment + (x.activeSales.map statuteSale).sum +
    (x.ordinary.entries.map statuteItem).sum
  gains.toNat - x.ordinary.allowedAllocable

theorem net_exact (x : Items) : net x = statuteNet x := by
  have hi := funext item_exact
  have ha := funext active_sale_exact
  simp only [net,statuteNet,hi,ha]
  omega

inductive IndividualReturn where
  | resident (status : Filing)
  | residentPartOnly (status : Filing)
  | chapter2AJointElection
  | residentSpouseSeparateFromNonresident
  | individualBankruptcyEstate
  deriving Repr, ToJson, FromJson

def threshold : IndividualReturn → Nat
  | .resident f | .residentPartOnly f => 100 * (TaxCode.Individual.A.niitThreshold f).toNat
  | .chapter2AJointElection => 25000000
  | .residentSpouseSeparateFromNonresident | .individualBankruptcyEstate => 12500000

def statuteThreshold : IndividualReturn → Nat
  | .resident .mfj | .resident .qss | .residentPartOnly .qss | .chapter2AJointElection => 25000000
  | .resident .mfs | .residentPartOnly .mfs
  | .residentSpouseSeparateFromNonresident | .individualBankruptcyEstate => 25000000/2
  | .residentPartOnly .mfj => 25000000
  | _ => 20000000

theorem threshold_exact (f : IndividualReturn) : threshold f = statuteThreshold f := by
  cases f with
  | resident s | residentPartOnly s => cases s <;> rfl
  | _ => rfl

structure Person where
  filing : IndividualReturn
  agi62 : Int
  excluded911a1 : Nat
  disallowed911d6 : Nat
  cfcPficMAGI : Int
  items : Items
  deriving Repr, ToJson, FromJson

/-- One or more entries for every unexpired interest. -/
inductive Purpose where
  | religious | charitable | scientific | literary | educational
  | preventCrueltyToChildrenOrAnimals
  | nationalOrInternationalAmateurCompetition (providesFacilitiesOrEquipment qualified501j : Bool)
  | other
  deriving Repr, ToJson, FromJson

def purpose170 : Purpose → Bool
  | .other => false
  | .nationalOrInternationalAmateurCompetition equipment qualified => !equipment || qualified
  | _ => true

structure Portion where
  items : Items
  distributedNII : Nat
  charitableNII642c : Nat
  deriving Repr, ToJson, FromJson

def undistributed (a : Portion) := net a.items - a.distributedNII - a.charitableNII642c

def statuteRemainder (a : Portion) :=
  statuteNet a.items - (a.distributedNII + a.charitableNII642c)

theorem remainder_exact (a : Portion) : undistributed a = statuteRemainder a := by
  simp only [undistributed,statuteRemainder,net_exact]
  omega

/-- For a qualified funeral trust, run once per beneficiary contract.
    Only an ESBT has an S portion, netted separately. -/
structure Fiduciary where
  unexpiredInterests : List Purpose
  agi67e : Int
  cfcPficAdjustmentToAGI : Int
  generalPortion : Portion
  esbtSPortionAndNetIncome641 : Option (Portion × Int) := none
  deriving Repr, ToJson, FromJson

inductive Subject where
  | individual (facts : Person)
  | domesticEstateOrNongrantorTrust (facts : Fiduciary)
  | nonresidentWithoutChapter2AElection | treatyNonresident | territoryResidentWithoutUSIncomeTaxReturn
  | exempt501 | charitableRemainder664 | otherSubtitleAExempt
  | grantorPortion | alaska646 | cemetery642i | foreignTrust | foreignEstate | otherEntity
  deriving Repr, ToJson, FromJson

structure Year where
  taxpayer : Subject
  shortMonthsFromAccountingChange : Option Nat := none
  deriving Repr, ToJson, FromJson

/-- Form 8960. Exact tax numerator in 1/12000 cent units preserves
    fractional thresholds for changes of accounting period. -/
structure Tax where
  adjustedIncomeCents : Int
  taxableNIICents : Nat
  thresholdTwelfthsOfCent : Nat
  baseTwelfthsOfCent : Nat
  tax12000thsOfCent : Nat
  deriving DecidableEq, Repr, ToJson

def assessment (months limit income : Nat) (adjusted : Int) : Tax :=
  let t := months * limit
  let base := min (12*income) (12*adjusted-t).toNat
  ⟨adjusted,income,t,base,38*base⟩

def taxConditions (months limit income : Nat) (a : Int) (x : Tax) : Prop :=
  let excess := 12*a.toNat - months*limit
  x.adjustedIncomeCents = a ∧ x.taxableNIICents = income ∧ x.thresholdTwelfthsOfCent = months*limit ∧
    x.baseTwelfthsOfCent ≤ 12*income ∧ x.baseTwelfthsOfCent ≤ excess ∧
    (x.baseTwelfthsOfCent = 12*income ∨ x.baseTwelfthsOfCent = excess) ∧
    x.tax12000thsOfCent = 38*x.baseTwelfthsOfCent

theorem lesser_base (k l n : Nat) (a : Int) (t : Tax) :
    assessment k l n a = t ↔ taxConditions k l n a t := by
  cases t
  simp only [assessment,taxConditions,Tax.mk.injEq]
  omega

def personal (k : Nat) (p : Person) : Tax :=
  assessment k (threshold p.filing) (net p.items)
    (Investment.adjusted p.agi62 p.excluded911a1 p.disallowed911d6 + p.cfcPficMAGI)

def personalLaw (k : Nat) (p : Person) (v : Tax) : Prop :=
  let a := p.agi62 + p.cfcPficMAGI + max 0 ((p.excluded911a1 : Int) - p.disallowed911d6)
  taxConditions k (statuteThreshold p.filing) (statuteNet p.items) a v

theorem personal_exact (k : Nat) (p : Person) (v : Tax) :
    personal k p = v ↔ personalLaw k p v := by
  have h : Investment.adjusted p.agi62 p.excluded911a1 p.disallowed911d6 + p.cfcPficMAGI =
      p.agi62 + p.cfcPficMAGI + max 0 ((p.excluded911a1 : Int) - p.disallowed911d6) := by
    unfold Investment.adjusted
    omega
  simp only [personal,personalLaw,h,net_exact,threshold_exact,lesser_base]

def estate (k : Nat) (f : Fiduciary) : Tax :=
  let s := f.esbtSPortionAndNetIncome641
  let u := undistributed f.generalPortion + (s.map (fun q => undistributed q.1)).getD 0
  assessment k 1565000 u (f.agi67e + f.cfcPficAdjustmentToAGI + (s.map Prod.snd).getD 0)

def estateLaw (k : Nat) (f : Fiduciary) (v : Tax) : Prop :=
  let u := statuteRemainder f.generalPortion
  let a := f.agi67e + f.cfcPficAdjustmentToAGI
  match f.esbtSPortionAndNetIncome641 with
  | none => taxConditions k 1565000 u a v
  | some (q,n) => taxConditions k 1565000 (u+statuteRemainder q) (a+n) v

theorem estate_exact (k : Nat) (f : Fiduciary) (v : Tax) :
    estate k f = v ↔ estateLaw k f v := by
  cases h : f.esbtSPortionAndNetIncome641 <;> simp [estate,estateLaw,h,remainder_exact,lesser_base]

def needMonths := "Number of months in the short tax year resulting from an accounting period change"
def needInterests := "Purposes of the unexpired interests of the estate or trust"
def needElection := "Separate resident-period computation or full-year Chapter 2A joint election"

def jointPartOnly : IndividualReturn → Bool
  | .residentPartOnly .mfj => true
  | _ => false

def run (x : Year) : Outcome Tax :=
  let n := x.shortMonthsFromAccountingChange.getD 12
  let wrong := n == 0 || n > 12
  match x.taxpayer with
  | .individual p =>
    if jointPartOnly p.filing then .needs needElection
    else if wrong then .needs needMonths
    else .ordinary (personal n p)
  | .domesticEstateOrNongrantorTrust f =>
    if f.unexpiredInterests.isEmpty then .needs needInterests
    else if f.unexpiredInterests.all purpose170 then .outside
    else if wrong then .needs needMonths
    else .special (estate n f)
  | _ => .outside

def law (x : Year) (y : Outcome Tax) : Prop :=
  let n := x.shortMonthsFromAccountingChange.getD 12
  match x.taxpayer with
  | .individual p =>
    if jointPartOnly p.filing then y = .needs needElection
    else if 0 < n ∧ n ≤ 12 then ∃ t, personalLaw n p t ∧ y = .ordinary t
    else y = .needs needMonths
  | .domesticEstateOrNongrantorTrust f =>
    (f.unexpiredInterests = [] ∧ y = .needs needInterests) ∨
    (f.unexpiredInterests ≠ [] ∧
      ((∀ i ∈ f.unexpiredInterests, purpose170 i = true) ∧ y = .outside ∨
       (∃ i ∈ f.unexpiredInterests, purpose170 i = false) ∧
          (if 0 < n ∧ n ≤ 12 then ∃ t, estateLaw n f t ∧ y = .special t else y = .needs needMonths)))
  | _ => y = .outside

theorem agrees (x : Year) (y : Outcome Tax) : run x = y ↔ law x y := by
  rcases x with ⟨s,m⟩
  cases s <;> simp only [run,law] <;> try exact eq_comm
  · simp only [← personal_exact,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    simp
    grind
  · simp only [← estate_exact,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq, List.all_eq_true]
    simp
    grind

def investor : Person := ⟨.resident .single,35000000,1200000,300000,0,
  ⟨⟨[⟨.disposition 4500000 .investment,false⟩,⟨.business 2800000 .passive469,true⟩,
       ⟨.receipt .interest 150000 .workingCapital,false⟩,⟨.distribution .s408 2000000,false⟩],250000⟩,
   [⟨4000000,[(.activeOrdinary,2900000),(.passive469,1400000),(.investment,-300000)],0⟩],0⟩⟩

theorem excluded_items_and_short_year :
    (personal 12 investor).tax12000thsOfCent = 209000*12000 ∧
    (assessment 12 1565000 1100000 1565000).tax12000thsOfCent = 0 ∧
    (assessment 6 1565000 1100000 1565000).tax12000thsOfCent = 38*6*1565000 ∧
    activeSale ⟨-5000,[(.passive469,-1000),(.activeOrdinary,-4000)],0⟩ = -1000 ∧
    run ⟨.nonresidentWithoutChapter2AElection,none⟩ = .outside := by decide +kernel

def surtax : Rule := rule law run agrees ⟨.individual investor,none⟩

end TaxLaw.CheckFederalInvestment
