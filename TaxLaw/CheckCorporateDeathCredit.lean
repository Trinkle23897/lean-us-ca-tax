import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.StateBequests

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace DeathCredit
open California (Date)

inductive Government where
  | state | subdivision | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Incidence where
  | gift | estate | inheritance | transferBecauseOfDeath | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure ProposedTax where
  legislator : Government
  imposedBecauseOf : Incidence
  deathOrCompletedGift : Date
  deriving Repr, ToJson, FromJson

inductive Prohibition where
  | outsideScope
  | preserveEarlierLiability
  | prohibited
  | prohibitedSubjectToHistoricalStateCredits
  deriving Repr, ToJson, DecidableEq

def stateCreditsPossible (q : ProposedTax) :=
  q.imposedBecauseOf != .gift && q.legislator == .state && q.deathOrCompletedGift.year ≤ 2004

def afterInitiative (q : ProposedTax) : Prohibition :=
  if q.legislator == .other || q.imposedBecauseOf == .other then .outsideScope
  else if q.deathOrCompletedGift.stamp < 19820608 then .preserveEarlierLiability
  else if stateCreditsPossible q then .prohibitedSubjectToHistoricalStateCredits
  else .prohibited

def InBan (q : ProposedTax) :=
  (q.legislator = .state ∨ q.legislator = .subdivision) ∧
  q.imposedBecauseOf ∈ [Incidence.gift,.estate,.inheritance,.transferBecauseOfDeath]

def Bar (q : ProposedTax) : Prohibition → Prop
  | .outsideScope => ¬ InBan q
  | .preserveEarlierLiability => InBan q ∧ q.deathOrCompletedGift.stamp ≤ 19820607
  | .prohibited => InBan q ∧ 19820608 ≤ q.deathOrCompletedGift.stamp ∧
      (q.imposedBecauseOf = .gift ∨ q.legislator = .subdivision ∨ 2005 ≤ q.deathOrCompletedGift.year)
  | .prohibitedSubjectToHistoricalStateCredits =>
      InBan q ∧ 19820608 ≤ q.deathOrCompletedGift.stamp ∧
      q.imposedBecauseOf ≠ .gift ∧ q.legislator = .state ∧ q.deathOrCompletedGift.year < 2005

def known (d : Date) := d.valid && d.year ≤ 2025

def prohibition (q : ProposedTax) :=
  if known q.deathOrCompletedGift then some (afterInitiative q) else none

theorem substance_and_date (q : ProposedTax) (r : Prohibition) :
    prohibition q = some r ↔ known q.deathOrCompletedGift ∧ Bar q r := by
  have s : q.legislator ≠ .other ↔ q.legislator = .state ∨ q.legislator = .subdivision := by
    cases q.legislator <;> simp
  have i : q.imposedBecauseOf ≠ .other ↔
      q.imposedBecauseOf ∈ [Incidence.gift,.estate,.inheritance,.transferBecauseOfDeath] := by
    cases q.imposedBecauseOf <;> simp
  cases r <;> simp only [prohibition,Bar,InBan,←s,←i] <;> simp [afterInitiative,stateCreditsPossible] <;> grind

def ban := established "核实死亡或赠与完成日期" substance_and_date ⟨.subdivision,.gift,⟨2025,6,15⟩⟩

structure Mandate where
  enactment : Nat
  legislatureMustProvideForCollection : Bool
  legislatureMustProvideForAdministration : Bool
  deriving Repr, ToJson, DecidableEq

def duty (_ : Unit) : Mandate := ⟨13302,true,true⟩

theorem statute_and_duties (x : Unit) (v : Mandate) : some (duty x) = some v ↔
    v.legislatureMustProvideForAdministration ∧ v.enactment = 13302 ∧ v.legislatureMustProvideForCollection := by
  cases v
  simp [duty,eq_comm,and_left_comm,and_comm,and_assoc]

def initiative := established "" statute_and_duties ()

/-- Marginal credit goes up by 0.8 percentage points at each of these
    adjusted estate values. Dollar cutoffs are those of former §2011(b)(1). -/
def thresholds := [40000,90000,140000,240000,440000,640000,840000,1040000,1540000,2040000,
  2540000,3040000,3540000,4040000,5040000,6040000,7040000,8040000,9040000,10040000]

def quarters (year : Nat) := min 4 (2005 - year)

def Fraction (year q : Nat) :=
  (year < 2002 ∧ q = 4) ∨ (year = 2002 ∧ q = 3) ∨
  (year = 2003 ∧ q = 2) ∨ (year = 2004 ∧ q = 1) ∨ (2005 ≤ year ∧ q = 0)

theorem stepdown (y q : Nat) : quarters y = q ↔ Fraction y q := by
  unfold quarters Fraction
  omega

structure Federal where
  taxableEstateCents : Nat
  estateTaxBeforeUnifiedCreditCents : Nat
  unifiedCreditCents : Nat
  otherMaximumThousandthsOfCent : Option Nat
  deriving Repr, ToJson, FromJson

def table (year taxableEstateCents : Nat) :=
  2 * quarters year * (thresholds.map (fun t => taxableEstateCents - (60000 + t)*100)).sum

def historicalMaximum (yr : Nat) (x : Federal) :=
  let principal := 1000 * (x.estateTaxBeforeUnifiedCreditCents - x.unifiedCreditCents)
  let raw := table yr x.taxableEstateCents
  min (min principal raw) (x.otherMaximumThousandthsOfCent.getD raw)

def Bounds (yr : Nat) (x : Federal) (n : Nat) :=
  ∃ q, Fraction yr q ∧
    let adjusted := x.taxableEstateCents - 6000000
    let schedule := 2 * q * (thresholds.map (fun t => adjusted - 100 * t)).sum
    let tax := 1000 * (x.estateTaxBeforeUnifiedCreditCents - x.unifiedCreditCents)
    n ≤ tax ∧ n ≤ schedule ∧ (∀ v ∈ x.otherMaximumThousandthsOfCent, n ≤ v) ∧
      (n = tax ∨ n = schedule ∨ x.otherMaximumThousandthsOfCent = some n)

theorem capped_by_each_limit (y : Nat) (x : Federal) (n : Nat) :
    historicalMaximum y x = n ↔ Bounds y x n := by
  have e (t : Nat) : x.taxableEstateCents - (60000 + t)*100 =
      x.taxableEstateCents - 6000000 - 100*t := by omega
  have least (t s : Nat) (cap : Option Nat) :
      min (min t s) (cap.getD s) = n ↔ n ≤ t ∧ n ≤ s ∧
        (∀ v ∈ cap, n ≤ v) ∧ (n = t ∨ n = s ∨ cap = some n) := by
    cases cap <;> simp <;> omega
  simp only [historicalMaximum,table,Bounds,←stepdown,e,least]
  simp

structure Estate where
  death : Date
  historicTaxableEstateAndLimits : Option Federal
  deriving Repr, ToJson, FromJson

inductive Period where
  | preInitiativeLaw
  | noStateDeathCreditSince2005
  | maximumThousandthsOfCent (n : Nat)
  deriving Repr, ToJson, DecidableEq

def maximum (x : Estate) : Option Period :=
  if !known x.death then none else
  match Legacy.regime x.death with
  | .preJune1982 => some .preInitiativeLaw
  | .noCredit => some .noStateDeathCreditSince2005
  | .estateCredit => x.historicTaxableEstateAndLimits.map fun f =>
      .maximumThousandthsOfCent (historicalMaximum x.death.year f)

def CreditAtDeath (x : Estate) : Period → Prop
  | .preInitiativeLaw => known x.death ∧ x.death.stamp < 19820608
  | .noStateDeathCreditSince2005 => known x.death ∧ 19820608 ≤ x.death.stamp ∧ 2005 ≤ x.death.year
  | .maximumThousandthsOfCent n => known x.death ∧ 19820608 ≤ x.death.stamp ∧ x.death.year ≤ 2004 ∧
     ∃ f, x.historicTaxableEstateAndLimits = some f ∧ Bounds x.death.year f n

theorem preserved_estates (x : Estate) (v : Period) : maximum x = some v ↔ CreditAtDeath x v := by
  unfold maximum Legacy.regime
  split <;> (try split) <;> (try split) <;> cases v <;>
    simp [CreditAtDeath,←capped_by_each_limit,Option.map_eq_some_iff] <;> grind

def oldEstate : Estate := ⟨⟨2004,12,31⟩,some ⟨210000000,80000000,55580000,none⟩⟩
def maxCredit := established "死亡日、当时联邦应税遗产及法定抵免限额" preserved_estates oldEstate

theorem last_year_quarter_then_zero :
    maximum oldEstate = some (.maximumThousandthsOfCent 2670000000) ∧
    maximum ⟨⟨2005,1,1⟩,none⟩ = some .noStateDeathCreditSince2005 ∧
    prohibition ⟨.state,.gift,⟨1982,6,7⟩⟩ = some .preserveEarlierLiability ∧
    prohibition ⟨.state,.gift,⟨1982,6,8⟩⟩ = some .prohibited := by decide +kernel

end DeathCredit
end TaxLaw.CheckCorporate
