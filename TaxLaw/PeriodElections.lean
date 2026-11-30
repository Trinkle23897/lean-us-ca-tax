import TaxLaw.MutualWaterTransfer
import TaxLaw.ElectedPeriod
namespace TaxLaw.EntityIncomeLaw
open Lean
structure ElectedYear where
    starts : California.Date
    facts : Accounts.Election
    firstYearAfter1986WithSameYearAsLastStartingIn1986 : Bool
    deriving Repr,ToJson,FromJson

def grandfather444 (x : ElectedYear) :=
  let e := x.facts
  x.firstYearAfter1986WithSameYearAsLastStartingIn1986 && e.madeProperly && !e.electionTerminatedPreviously &&
    e.entity != .other && (!e.tiered || e.tierAllSameYearPartnershipsOrS) && Accounts.deferral e > 0

def available444 (x : ElectedYear) :=
   Accounts.periodChoice x.facts || grandfather444 x

def ready444 (x : ElectedYear) :=
    x.starts.valid && x.starts.year ≥ 1987 && Accounts.proper x.facts &&
      !(x.facts.tiered && x.facts.tierAllSameYearPartnershipsOrS && x.facts.entity == .services)

def chosenYear (ca : Bool) (x : ElectedYear) : Option Accounts.Conditions :=
   if !ready444 x then none
   else if grandfather444 x then
     some ⟨true, Accounts.deferral x.facts,!ca && x.facts.entity != .services,x.facts.entity == .services⟩
   else some (Accounts.conditions ca x.facts)

theorem payments_and_service_limit (ca : Bool) (x : ElectedYear) (v : Accounts.Conditions) :
    chosenYear ca x=some v ↔
      ready444 x ∧ v.defers=Accounts.deferral x.facts ∧ (v.allowed ↔ available444 x) ∧
       (v.requiredForm ↔ v.allowed ∧ ¬ca ∧ x.facts.entity ≠ .services) ∧
       (v.limit280H ↔ v.allowed ∧ x.facts.entity = .services) := by
    cases v; simp [chosenYear,available444,Accounts.conditions]; grind

def fsYear (endMonth : Nat) : ElectedYear :=
    ⟨⟨2025,(endMonth%12)+1,1⟩,⟨.partner,12,endMonth,none,false,false,false,true⟩,false⟩

def depositAccount (s : Accounts.Payment) : Option Accounts.Account :=
    if Accounts.properForm s then some (Accounts.payment s) else none

/-- Form 8752 dollar threshold is in cents. Refunds and new deposits
    depend on the outstanding balance, after applying the threshold. -/
theorem returning_prior_balance (s : Accounts.Payment) (v : Accounts.Account) :
   depositAccount s=some v ↔
      Accounts.properForm s ∧
      v.federal=Accounts.conditions false s.choice ∧ v.state=Accounts.conditions true s.choice ∧
      (v.fileEvenIfZero ↔ v.federal.requiredForm ∨ s.terminating) ∧
      v.netBaseCents=(if v.federal.requiredForm && !s.terminating
         then (s.base.map (Accounts.netBase v.federal.defers)).getD 0 else 0) ∧
      v.tentativeCents=DRD.ratio 38 100 v.netBaseCents ∧
      v.afterThresholdCents=(if v.tentativeCents ≤ 50000 && !s.priorAbove500 then 0 else v.tentativeCents) ∧
      v.extraCents+s.priorBalanceCents=v.refundCents+v.afterThresholdCents ∧
      (v.extraCents=0 ∨ v.refundCents=0) := by
    cases v; simp only [depositAccount,Accounts.payment]; grind

inductive Beneficiary where
    | trustBeneficiary | partner | sOwner | otherOwner
    deriving Repr,DecidableEq,ToJson,FromJson
structure ShortIncome where
   forced1986CorporateChange : Bool
   forced17551_5Change : Bool
   includesSeveralBusinessYears : Bool
   recipient : Beneficiary
   similarUSSpread : Bool
   choosesOneYear : Bool
   excessIncomeOfThisInterest : Nat
   fiscalYearsSinceFirstStartingAfter1986 : Nat
   shortYearEndsThisYear : Bool
   soldInYear : Option Nat
   deriving Repr,ToJson,FromJson

def spreadAllowed (x : ShortIncome) :=
   (x.forced1986CorporateChange || x.forced17551_5Change) && x.includesSeveralBusinessYears &&
    x.similarUSSpread && !x.choosesOneYear

def saleRelevant (x : ShortIncome) :=
   x.recipient == .partner || x.recipient == .sOwner

/-- Run per disposed or retained interest. Annual income is in
    quarter-dollar units. Basis additions are in whole dollars. -/
structure ShortAllocation where
   initiatedWithFTBConsent : Bool
   spread : Bool
   ordinaryInclusionQuarters : Nat
   assumedIncludedForSpreadBasis : Nat
   deriving Repr,DecidableEq,ToJson

def shortPeriod (s : ShortIncome) : ShortAllocation :=
   let i := s.fiscalYearsSinceFirstStartingAfter1986
   let year := if saleRelevant s then s.soldInYear.getD 3 else 3
   let amount := if spreadAllowed s then
       Accounts.transitionSpread i true (year==i) (i ≤ year) s.excessIncomeOfThisInterest
     else if s.shortYearEndsThisYear && s.includesSeveralBusinessYears &&
       (s.forced1986CorporateChange || s.forced17551_5Change) then 4*s.excessIncomeOfThisInterest else 0
   ⟨s.forced1986CorporateChange,spreadAllowed s,amount,
    if spreadAllowed s && saleRelevant s && i==0 then s.excessIncomeOfThisInterest else 0⟩

theorem short_interest (s : ShortIncome) (v : ShortAllocation) :
   some (shortPeriod s)=some v ↔
    let i := s.fiscalYearsSinceFirstStartingAfter1986
    let last := if saleRelevant s then s.soldInYear.getD 3 else 3
    let excess := s.excessIncomeOfThisInterest
    v.initiatedWithFTBConsent=s.forced1986CorporateChange ∧ v.spread=spreadAllowed s ∧
    v.ordinaryInclusionQuarters=(if v.spread then
      (if last<i ∨ 3<i then 0 else if i=last then (4-i)*excess else excess)
      else if s.shortYearEndsThisYear && s.includesSeveralBusinessYears &&
        (s.forced1986CorporateChange || s.forced17551_5Change) then 4*excess else 0) ∧
    v.assumedIncludedForSpreadBasis=(if i=0 ∧ v.spread ∧ saleRelevant s then excess else 0) := by
   cases v; simp [shortPeriod,Accounts.transitionSpread]; grind

def oldSInterest (y : Nat) : ShortIncome :=
   ⟨true,false,true,.sOwner,true,false,24000,y,y==0,some 1⟩
end TaxLaw.EntityIncomeLaw
