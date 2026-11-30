import TaxLaw.HsaTrustAndCare
import California.Nominal

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

/-- One payment. The medical, rollover, and correction slices are disjoint.
    Positive earnings on a successful correction are a separate inclusion. -/
structure AccountPayment where
  received : Date
  cashForExpensesOrPersonalUse : Nat
  costs : List HealthExpense
  redepositedForSameBeneficiary : Option (Date × Nat)
  lastExcludedRolloverReceipt : Option Date
  correctionPrincipal : Nat
  excessAcrossAccountsAfterPriorCorrections : Nat
  extendedReturnDeadline : Option Date
  entireAttributableNetIncomeReturned : Bool
  correctionEarnings : Nat
  afterDeathOr72m7Disability : Bool
  afterStatutoryMedicareAgeDate : Bool
  transferOfInterestUnder121DivorceInstrument : Bool
  deriving Repr, ToJson, FromJson

def paymentKnown (q : AccountPayment) :=
  q.received.valid &&
  q.redepositedForSameBeneficiary.all (fun (d,_) => d.valid && q.received.stamp ≤ d.stamp) &&
  q.lastExcludedRolloverReceipt.all (fun d => d.valid && d.stamp ≤ q.received.stamp && (ISO.afterMonths d 12).valid) &&
  ((q.correctionPrincipal == 0 && q.correctionEarnings == 0) ||
   (q.correctionPrincipal > 0 && q.extendedReturnDeadline.any (·.valid) &&
     q.correctionPrincipal ≤ q.excessAcrossAccountsAfterPriorCorrections))

def rolled (q : AccountPayment) := (q.redepositedForSameBeneficiary.map Prod.snd).getD 0
def timelyDeposit (q : AccountPayment) :=
  q.redepositedForSameBeneficiary.any (fun (d,_) =>
    d.stamp ≤ (California.Statute.plusDays 60 q.received).stamp)
def priorRolloverBar (q : AccountPayment) :=
  q.lastExcludedRolloverReceipt.any fun d => q.received.stamp < (ISO.afterMonths d 12).stamp
def excludedRollover (q : AccountPayment) :=
  if paymentKnown q && timelyDeposit q && !priorRolloverBar q then rolled q else 0
def timelyCorrection (q : AccountPayment) :=
  q.extendedReturnDeadline.any fun d => q.received.stamp ≤ d.stamp
def corrected (q : AccountPayment) :=
  paymentKnown q && q.correctionPrincipal > 0 && timelyCorrection q && q.entireAttributableNetIncomeReturned
def usedMedically (q : AccountPayment) := min q.cashForExpensesOrPersonalUse (eligibleMedical q.costs)
def accountOutflow (q : AccountPayment) (deemed : Nat) :=
  q.cashForExpensesOrPersonalUse + rolled q + q.correctionPrincipal + q.correctionEarnings + deemed
def correctedPrincipal (q : AccountPayment) := if corrected q then q.correctionPrincipal else 0
def separateIncome (q : AccountPayment) := if corrected q then q.correctionEarnings else 0
def ordinaryInclusion (q : AccountPayment) (deemed : Nat) :=
  accountOutflow q deemed - usedMedically q - excludedRollover q - correctedPrincipal q - separateIncome q
def noPenalty (q : AccountPayment) := q.afterDeathOr72m7Disability || q.afterStatutoryMedicareAgeDate
def additionalCents (q : AccountPayment) (deemed : Nat) :=
  if noPenalty q then 0 else 20 * ordinaryInclusion q deemed

theorem all_outflow_accounted_for (q : AccountPayment) (deemed : Nat) :
    ordinaryInclusion q deemed + separateIncome q + correctedPrincipal q +
       excludedRollover q + usedMedically q = accountOutflow q deemed ∧
    deemed ≤ ordinaryInclusion q deemed := by
  unfold ordinaryInclusion separateIncome correctedPrincipal excludedRollover usedMedically accountOutflow
  split <;> split <;> omega

theorem waiver_keeps_inclusion (q : AccountPayment) (deemed : Nat) :
    let retired := {q with afterStatutoryMedicareAgeDate := true}
    additionalCents retired deemed = 0 ∧ ordinaryInclusion retired deemed = ordinaryInclusion q deemed := by
  refine ⟨?_, rfl⟩
  simp [additionalCents,noPenalty]

inductive Successor where
  | designatedSpouse | nondesignatedSpouse | estate | anotherPerson
  deriving Repr, ToJson, FromJson, DecidableEq

structure InheritedHsa where
  death : Date
  recipient : Successor
  valueAtDeath : Nat
  /-- Qualified expenses incurred before death and paid by this recipient. -/
  expenses : List (Date × Nat)
  appropriate691cDeduction : Nat
  deriving Repr, ToJson, FromJson

def knownInheritance (i : InheritedHsa) :=
  i.death.valid && (ISO.afterMonths i.death 12).valid && i.expenses.all (·.1.valid)
def spouseContinues (i : InheritedHsa) := i.recipient == .designatedSpouse
def estateReports (i : InheritedHsa) := i.recipient == .estate
def withinOneYear (i : InheritedHsa) (expense : Date × Nat) :=
  i.death.stamp < expense.1.stamp && ISO.within i.death 12 expense.1
def paidAfterDeath (i : InheritedHsa) :=
  if spouseContinues i || estateReports i then 0
  else min i.valueAtDeath (((i.expenses.filter (withinOneYear i)).map Prod.snd).sum)
def inheritedIncome (i : InheritedHsa) :=
  if spouseContinues i then 0 else i.valueAtDeath - paidAfterDeath i

theorem estate_on_last_return (i : InheritedHsa) (estate : i.recipient = .estate) :
    inheritedIncome i = i.valueAtDeath := by
  simp [inheritedIncome,paidAfterDeath,spouseContinues,estateReports,estate]

def paymentRows (t : HsaTrust) (q : AccountPayment) (death : Option InheritedHsa) : List (List (Norm Effect)) :=
  let ok := paymentKnown q && (qualifiedTrust t || t.deemedDistribution408e2Or4 > 0)
  let d := t.deemedDistribution408e2Or4
  let taxable := ordinaryInclusion q d
  let amount := fun (test : Bool) n => [clause (ok ∧ test) False (Effect.dollars n)]
  let note := fun (test : Bool) s => [clause (ok ∧ test) False (Effect.instruction s)]
  let prior := priorRolloverBar q
  let nonspouse := death.any (fun i => knownInheritance i && !spouseContinues i)
  let estate := death.any estateReports
  let inherited := fun (f : InheritedHsa → Nat) => (death.map f).getD 0
  [amount true (usedMedically q),
   [clause ok False (.dollars taxable),
    clause (¬ok) False (.review "Verify dates, trust, excess and disjoint payment slices.")],
   amount (corrected q) (correctedPrincipal q),
   note (q.correctionPrincipal > 0 && timelyCorrection q) "Returned by extended filing deadline.",
   note (q.correctionPrincipal > 0 && q.entireAttributableNetIncomeReturned) "Accompanied by all attributable net income.",
   amount (corrected q) (separateIncome q),
   amount true q.excessAcrossAccountsAfterPriorCorrections,
   [clause (ok ∧ taxable > 0) (noPenalty q) (.cents (additionalCents q d))],
   note q.afterDeathOr72m7Disability "Waive twenty percent additional tax.",
   note q.afterStatutoryMedicareAgeDate "Waive additional tax after the statutory age date.",
   amount (rolled q > 0) (excludedRollover q),
   [clause (ok ∧ timelyDeposit q) prior (.instruction "Deposit for the same beneficiary by day 60.")],
   note prior "Previously excluded rollover within one year blocks this rollover.",
   amount true (usedMedically q),
   note q.transferOfInterestUnder121DivorceInstrument "Nontaxable transfer of interest. Spouse or former spouse becomes the beneficiary.",
   [clause (death.any spouseContinues) False (.instruction "Spouse continues the account as beneficiary.")],
   [clause nonspouse False (.instruction "Noncontinuing recipient."),
    clause (death.any fun i => !knownInheritance i) False (.review "Verify payment dates and death anniversary.")],
   [clause nonspouse False (.instruction "HSA status ends on the date of death.")],
   [clause nonspouse False (.dollars (inherited inheritedIncome)),
    clause (nonspouse ∧ estate) False (.instruction "Decedent's last taxable year."),
    clause (nonspouse ∧ ¬estate) False (.instruction "Recipient's taxable year including death.")],
   [clause nonspouse estate (.dollars (inherited paidAfterDeath))],
   [clause (nonspouse ∧ inherited inheritedIncome > 0 ∧
      death.any (fun i => i.recipient == .anotherPerson)) False
        (.dollars (inherited InheritedHsa.appropriate691cDeduction))]]

def hsaWithdrawal : AccountPayment :=
  ⟨⟨2025,8,1⟩,2000,[⟨.care213d,true,true,true,false,1500,100⟩],
    none,none,0,0,none,false,0,false,false,false⟩

set_option maxRecDepth 40000 in
theorem sixty_day_deposit :
    let p := {hsaWithdrawal with redepositedForSameBeneficiary := some (⟨2025,9,30⟩,500)}
    excludedRollover p = 500 ∧
    excludedRollover {p with lastExcludedRolloverReceipt := some ⟨2024,8,2⟩} = 0 ∧
    excludedRollover {p with redepositedForSameBeneficiary := some (⟨2025,10,1⟩,500)} = 0 := by
  decide +kernel

end TaxLaw.IncomeDeductionsLaw
