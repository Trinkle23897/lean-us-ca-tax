import TaxLaw.ConvertedFarm
namespace TaxLaw.Rebuilding
open Lean
open Disposition SourceReading
-- P.L. 105-34 §312(d) as amended by 105-206 §6005(e)(3).
-- Includes August 5 itself. Events predating May 7 were unaffected.
structure TransitionFacts where
  saleStamp : Nat
  soldByContractBindingAugust5 : Bool
  noGain1034FromTimelyNewHomeOrBindingAcquisition : Bool
  expatriate877 : Bool
  currentFederalElection : Bool
  heldAugust5AndFailsOrdinaryTests : Bool
  deriving Repr

def available (p : TransitionFacts) :=
  p.saleStamp > 19970506 && (p.saleStamp ≤ 19970805 ||
    (!p.expatriate877 && (p.soldByContractBindingAugust5 ||
       p.noGain1034FromTimelyNewHomeOrBindingAcquisition)))

-- State cannot create an independent §121(f), §312(d)(2)/(4)
-- or §121(d)(9) election. A revocation removes the latter.
def oldRule (p : TransitionFacts) (requestCalifornia : Option Bool) : Option Bool :=
  let made := p.currentFederalElection
  if (made && !available p) || (requestCalifornia.getD made != made) then none
  else some (made || p.saleStamp ≤ 19970506)

def waivedReason (p : TransitionFacts) :=
  oldRule p none == some false && 19970805 ≤ p.saleStamp && p.saleStamp < 19990805 &&
    p.heldAugust5AndFailsOrdinaryTests

theorem old_federal_binds (p : TransitionFacts) (ca : Bool) :
    (ca ≠ p.currentFederalElection → oldRule p (some ca) = none) ∧
    (p.saleStamp = 19970805 → available p) ∧
    (19970805 < p.saleStamp → p.expatriate877 → available p = false) ∧
    (waivedReason p → 19970805 ≤ p.saleStamp ∧ p.saleStamp < 19990805 ∧
       p.heldAugust5AndFailsOrdinaryTests) := by
  simp [available,waivedReason,oldRule]; grind

-- §121(d)(11) is empty in the base snapshot. Distinguish the
-- special 2010 federal decedent election from RTC §17152(f).
inductive Inherited where
  | estate | individual1022 | qualifyingRevocable645 | other
  deriving DecidableEq

def earlierTacking (ca : Bool) (yearDied : Nat) (valid301c : Bool)
    (seller : Inherited) (owned used : Nat) : Nat × Nat :=
  if !ca && yearDied == 2010 && valid301c && seller != .other then (owned,used)
  else (0,0)

theorem historical_decedent (yearDied : Nat) (e : Bool) (s : Inherited) (a b : Nat) :
    earlierTacking true yearDied e s a b = (0,0) ∧
    (earlierTacking false yearDied e s a b ≠ (0,0) ↔
     yearDied = 2010 ∧ e ∧ s ≠ .other ∧ (a > 0 ∨ b > 0)) := by
  simp [earlierTacking]; grind

def amends17152GH (saleStamp : Nat) := decide (20100101 ≤ saleStamp)
theorem joined_transition (saleStamp : Nat) :
    (amends17152GH saleStamp ↔ 20091231 < saleStamp ∧ 20100101 ≤ saleStamp) ∧
    (20250101 ≤ saleStamp → amends17152GH saleStamp) := by
  simp [amends17152GH]; omega

theorem earlier_conversion (d amount gain spent : Nat) :
    let y := originalConversion.rule.run
      (⟨some true,.earlier d amount gain spent⟩ : Subject Original)
    let v := min gain (amount-spent)
    (d < 19530101 → y = Decision.effect
       (ConversionAnswer.money ⟨v,gain-v,[spent]⟩)) ∧
    (19530101 ≤ d → y = (Decision.outside : Decision ConversionAnswer)) := by
  simp [originalConversion,direct,checked,applyWhen,unavailable]

theorem earlier_realty (x : Conversion) (h : taking x.reason)
    (k : x.productiveOrInvestmentRealNotForSale) (hb : x.disasterHomeOrContents = false) :
    (condemned true x ↔ 19601231 < x.disposed.stamp) ∧
    replacementYears true x = if x.disposed.stamp > 19761231 then 3 else 2 := by
  have a : assistedWeather x.reason = false := by
    cases v : x.reason <;> simp [assistedWeather,taking,v] at *
  simp [replacementYears,condemned,h,k,hb,a]; grind
end TaxLaw.Rebuilding
