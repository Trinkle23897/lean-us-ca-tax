import TaxLaw.StatutoryCheck
import TaxLaw.TrustIncome
import TaxLaw.BusinessDays

namespace TaxLaw.CheckTrustElections
open Lean StatutoryCheck TrustIncome California

structure Carry where
  properlyPaidOrCreditedOn : Date
  paidOrCredited : Nat
  designatedFor2025 : Nat
  timelyFederalElection : Bool
  accountingIncome : Nat
  dni : Nat
  distributedOrRequiredDuring2025 : Nat
  treatedAsPaidIn2024 : Nat
  otherPaymentsAlreadyMovedTo2025 : Nat
  deriving Repr, FromJson, ToJson

def start : Date := ⟨2026,1,1⟩

def unused (x : Carry) :=
  max x.accountingIncome x.dni - (x.distributedOrRequiredDuring2025 - x.treatedAsPaidIn2024)

def valid (x : Carry) :=
  x.properlyPaidOrCreditedOn.valid && x.properlyPaidOrCreditedOn.year == 2026 &&
  x.treatedAsPaidIn2024 ≤ x.distributedOrRequiredDuring2025 &&
  x.otherPaymentsAlreadyMovedTo2025 ≤ unused x

def carry (x : Carry) : Nat :=
  let days := civilDay x.properlyPaidOrCreditedOn + 1 - civilDay start
  if elected days x.timelyFederalElection then
    min x.paidOrCredited (min x.designatedFor2025 (unused x - x.otherPaymentsAlreadyMovedTo2025))
  else 0

def Allowed (x : Carry) (n : Nat) : Prop :=
  n = 0 ∨
    (x.timelyFederalElection ∧ civilDay start ≤ civilDay x.properlyPaidOrCreditedOn ∧
      civilDay x.properlyPaidOrCreditedOn < civilDay start + 65 ∧
      n ≤ x.paidOrCredited ∧ n ≤ x.designatedFor2025 ∧
      n + x.otherPaymentsAlreadyMovedTo2025 + (x.distributedOrRequiredDuring2025 - x.treatedAsPaidIn2024)
         ≤ max x.accountingIncome x.dni)

def Carried (x : Carry) (n : Nat) : Prop := Allowed x n ∧ ¬Allowed x (n+1)

theorem maximum_election (x : Carry) (n : Nat) : carry x = n ↔ Carried x n := by
  have window (a b : Nat) (e : Bool) : elected (a+1-b) e ↔ e ∧ b ≤ a ∧ a < b+65 := by
    cases e <;> simp [elected]; omega
  simp only [carry, window,Carried,Allowed,unused]
  grind

structure GiftProof where
  properlyPaidOrCreditedUnderInstrument : Bool
  specificSumOrProperty : Bool
  onlyOutOfIncome : Bool
  annuityOrItsSubstitute : Bool
  /-- The bequest designates the residue or corpus as such. A specific
      asset paid out of corpus is tested as specific property. -/
  giftOfResidueOrCorpusAsSuch : Bool
  instrumentRequiresMoreThanThreeInstallments : Bool
  installments : Nat
  charity642cDisregarding508d6814948c4 : Bool
  paidNowBut651or661AppliedForPreviousYear : Bool
  deriving Repr, FromJson, ToJson

def specialGift (g : GiftProof) :=
  noDistribution ⟨g.properlyPaidOrCreditedUnderInstrument && g.specificSumOrProperty,
    g.onlyOutOfIncome || g.annuityOrItsSubstitute || g.giftOfResidueOrCorpusAsSuch ||
      g.instrumentRequiresMoreThanThreeInstallments,g.installments,g.charity642cDisregarding508d6814948c4,
    g.paidNowBut651or661AppliedForPreviousYear⟩

def Excluded (g : GiftProof) : Prop :=
  (g.specificSumOrProperty ∧ ¬g.onlyOutOfIncome ∧ g.properlyPaidOrCreditedUnderInstrument ∧
    ¬g.annuityOrItsSubstitute ∧ ¬g.giftOfResidueOrCorpusAsSuch ∧ ¬g.instrumentRequiresMoreThanThreeInstallments ∧
    g.installments ∈ [1,2,3]) ∨ g.charity642cDisregarding508d6814948c4 ∨
    g.paidNowBut651or661AppliedForPreviousYear

theorem exclusions (g : GiftProof) : specialGift g ↔ Excluded g := by
  simp [specialGift,noDistribution,Excluded]
  grind

theorem specific_property_from_principal :
    let house : GiftProof := ⟨true,true,false,false,false,false,1,false,false⟩
    specialGift house = true ∧
    specialGift {house with giftOfResidueOrCorpusAsSuch := true} = false := by decide +kernel

inductive Facts where
  | distribution (payment : Carry)
  | inclusion661and662 (gift : GiftProof)
  | separateShares (beneficiaries : Nat) (separateAndIndependentUnderRegulations : Bool)
  deriving Repr, FromJson, ToJson

inductive Result where
  | deemedDecember312025 (amount : Nat) (independentStateElection : Bool)
  | exclusionFrom661aAnd662a (yes : Bool)
  | separateSharesRequiredFederallyForDNIOnly (yes independentStateElection : Bool)
  deriving Repr, ToJson, DecidableEq

def repeatPayment : Outcome Result := .needs "Check payment date and earlier elections and distributions."

def run (state : Bool) : Facts → Outcome Result
  | .distribution x =>
    if valid x then .ordinary (.deemedDecember312025 (carry x) false) else repeatPayment
  | .inclusion661and662 x =>
    if state then .outside else if specialGift x then .special (.exclusionFrom661aAnd662a true)
      else .ordinary (.exclusionFrom661aAnd662a false)
  | .separateShares count distinct =>
    .ordinary (.separateSharesRequiredFederallyForDNIOnly (count > 1 && distinct) false)

def Law (state : Bool) (q : Facts) (v : Outcome Result) : Prop :=
  match q with
  | .distribution x => (¬valid x ∧ v = repeatPayment) ∨
    (valid x ∧ ∃ dollars, Carried x dollars ∧ v = .ordinary (.deemedDecember312025 dollars false))
  | .inclusion661and662 x => (state ∧ v = .outside) ∨
    (¬state ∧ ((Excluded x ∧ v = .special (.exclusionFrom661aAnd662a true)) ∨
     (¬Excluded x ∧ v = .ordinary (.exclusionFrom661aAnd662a false))))
  | .separateShares count distinct =>
    ∃ separate : Bool, (separate ↔ distinct ∧ 2 ≤ count) ∧
      v = .ordinary (.separateSharesRequiredFederallyForDNIOnly separate false)

theorem agrees (state : Bool) (q : Facts) (v) : run state q = v ↔ Law state q v := by
  cases q
  case separateShares n d =>
    have iff (b : Bool) : (b ↔ d ∧ 2 ≤ n) ↔ b = (n > 1 && d) := by
      rw [Bool.eq_iff_iff]; simp; grind
    simp only [run,Law,iff,exists_eq_left,eq_comm]
  all_goals simp [run,Law,← maximum_election,← exclusions] <;> grind

def last : Carry := ⟨⟨2026,3,6⟩,20000,15000,true,100000,95000,91000,2500,0⟩

def elections (state : Bool) : Rule :=
  rule (Law state) (run state) (agrees state) (.distribution last)

theorem day_65_versus_66 :
    carry last = 11500 ∧ carry {last with properlyPaidOrCreditedOn := ⟨2026,3,7⟩} = 0 ∧
    carry {last with timelyFederalElection := false} = 0 := by decide +kernel

end TaxLaw.CheckTrustElections
