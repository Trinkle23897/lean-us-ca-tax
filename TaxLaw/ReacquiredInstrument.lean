import TaxLaw.SatisfiedDebt
namespace TaxLaw.ExclusionLaw
open Lean
-- §108(i). One applicable debt instrument; calendar years. This
-- vintage cannot be used to defer a 2025 discharge.
inductive Redeemed
  | cash | exchangeOrDebtModification | stockOrInterest | contribution | forgivenInFull
  | otherEstablishedAcquisition | no
  deriving Repr,ToJson,FromJson,DecidableEq
structure Rebuy where
  year : Nat
  debtInstrumentIssuedByCCorporationOrForBusiness : Bool
  debtorOrRelated108e4 : Bool
  acquired : Redeemed
  statementCorrectReturnAndTaxpayerIncludingPassThruEntity : Bool
  identifiesInstrumentAndDeferredAmount : Bool
  deriving Repr,ToJson,FromJson

-- Election is irrevocable and displaces (a)(1)(A)-(D) on the
-- elected income. The answer is the first year of the 5-year period.
def eligibleRebuy (ca : Bool) (x : Rebuy) : Option Nat :=
 if ca || x.year<2009 || x.year>2010 || x.acquired == .no ||
    !x.debtInstrumentIssuedByCCorporationOrForBusiness || !x.debtorOrRelated108e4 ||
    !x.statementCorrectReturnAndTaxpayerIncludingPassThruEntity ||
    !x.identifiesInstrumentAndDeferredAmount then none
 else some (x.year + if x.year==2009 then 5 else 4)
def ValidElection (x : Rebuy) : Prop :=
 x.debtInstrumentIssuedByCCorporationOrForBusiness ∧ x.debtorOrRelated108e4 ∧
 x.acquired ≠ .no ∧ (x.year=2009 ∨ x.year=2010) ∧
 x.statementCorrectReturnAndTaxpayerIncludingPassThruEntity ∧ x.identifiesInstrumentAndDeferredAmount
theorem federal_only (ca : Bool) (x : Rebuy) (v : Option Nat) :
 some (eligibleRebuy ca x)=some v ↔
 (v=none ∧ (ca ∨ ¬ValidElection x)) ∨
 (v=some 2014 ∧ ca=false ∧ ValidElection x) := by
 cases v <;> simp [eligibleRebuy,ValidElection] <;> grind
def irrevocableAndABCDBar (ca : Bool) (x : Rebuy) :=
 let t:=(eligibleRebuy ca x).isSome
 (t,t)
theorem deferral_bar (ca : Bool) (x : Rebuy) (v : Bool × Bool) :
 some (irrevocableAndABCDBar ca x)=some v ↔
 (v.1=true ↔ ¬ca ∧ ValidElection x) ∧ (v.2=true ↔ ¬ca ∧ ValidElection x) := by
 have k := (federal_only ca x _).mp rfl
 cases h : eligibleRebuy ca x <;> cases v <;> simp [irrevocableAndABCDBar,h] at * <;> grind

inductive EarlierEvent where
 | death | liquidation | saleSubstantiallyAll | cessation | saleExchangeOrRedemptionOfInterest
 | approvedSimilar | other
 deriving Repr,ToJson,FromJson,DecidableEq
structure Timing where
  election : Rebuy
  year : Nat
  event : EarlierEvent
  -- In a title 11 or similar case supply the year of the day
  -- immediately before filing. Earliest effective event only.
  effectiveEventYear : Nat
  electedIncome : Nat
  deferredDeduction : Nat
  deriving Repr, ToJson, FromJson

-- Return exact fifths. The event draws any remaining balance.
def yearsBefore (s : Timing) (atYear : Nat) :=
 if s.event != .other && s.effectiveEventYear<atYear then 5 else min 5 (atYear-2014)
def yearsNow (s : Timing) := yearsBefore s (s.year+1)-yearsBefore s s.year
def payouts (s : Timing) :=
 if (eligibleRebuy false s.election).isNone ||
     (s.event != .other && s.effectiveEventYear<s.election.year) ||
      s.deferredDeduction>s.electedIncome then none else
 some (yearsNow s,s.electedIncome*yearsNow s,s.deferredDeduction*yearsNow s)
def draw (y : Nat) := if 2014≤y ∧ y≤2018 then 1 else 0
def portions (s : Timing) :=
 if s.event = .other ∨ s.year<s.effectiveEventYear then draw s.year
 else if s.year=s.effectiveEventYear then 5-(s.year-2014) else 0
theorem accelerated (s : Timing) : yearsNow s=portions s := by
 simp [yearsNow,yearsBefore,portions,draw]; grind
theorem never_six (s : Timing) (n : Nat) :
 yearsBefore s n + yearsNow {s with year:=n} = yearsBefore s (n+1) ∧
 yearsBefore s (n+1)≤5 := by
 simp [yearsBefore,yearsNow]; grind

theorem ratable (s : Timing) (v : Nat × Nat × Nat) :
 payouts s=some v ↔ ValidElection s.election ∧
 (s.event≠.other → s.election.year≤s.effectiveEventYear) ∧
 s.deferredDeduction≤s.electedIncome ∧ v.1=portions s ∧
 v.2.1=s.electedIncome*v.1 ∧ v.2.2=s.deferredDeduction*v.1 := by
 have k := (federal_only false s.election _).mp rfl
 rcases v with ⟨p,a,b⟩
 cases h : eligibleRebuy false s.election <;> simp [payouts,accelerated,h] at * <;> grind

def redeemedBond : Rebuy := ⟨2009,true,true,.exchangeOrDebtModification,true,true⟩
def ceased (y : Nat) : Timing := ⟨redeemedBond,y,.cessation,2016,30001,4500⟩
end TaxLaw.ExclusionLaw
