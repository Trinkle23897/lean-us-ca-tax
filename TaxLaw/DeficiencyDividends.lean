import TaxLaw.AdditionalCompanyTaxes
import TaxLaw.Options
import California.Nominal

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EstablishedBy where
  | finalCourtDecision | closingAgreement7121 | bilateralRegulatoryAgreement | other
  deriving Repr, FromJson, ToJson, DecidableEq

structure PaidAfterDetermination where
  paid : Date
  qualified561IfPaidInLiabilityYear : Nat
  precedesClaimOnSameDay : Bool
  deriving Repr, FromJson, ToJson

structure DeficiencyClaim where
  legalBasis : EstablishedBy
  establishes541OrPredecessor : Bool
  findingOfIntentionalFraudOrWillfulNonfiling : Bool
  determination : Date
  payments : List PaidAfterDetermination
  dulyFiled : Option Date
  appliedAgainstDeficiency : Nat
  overpaymentCentsAfterRelief : Nat
  inJeopardy : Bool
  disallowed : Option (Date × Nat)
  asOf : Date
  deriving Repr, FromJson, ToJson

def day90 (d : DeficiencyClaim) := California.Statute.plusDays 90 d.determination
def day120 (d : DeficiencyClaim) := California.Statute.plusDays 120 d.determination
def twoYears (d : DeficiencyClaim) := ISO.afterMonths d.determination 24
def validRecord (d : DeficiencyClaim) :=
  let known := fun (s : Date) => s.valid && s.stamp ≤ d.asOf.stamp
  d.asOf.valid && known d.determination && d.payments.all (fun p => known p.paid) &&
    d.dulyFiled.all known && d.disallowed.all (fun (s,_) => known s && d.dulyFiled.any (·.stamp ≤ s.stamp))
def determined (d : DeficiencyClaim) :=
  validRecord d && d.legalBasis != .other && d.establishes541OrPredecessor
def timely (d : DeficiencyClaim) :=
  d.dulyFiled.any (fun s => d.determination.stamp ≤ s.stamp && s.stamp ≤ (day120 d).stamp)
def eligibleAfter (d : DeficiencyClaim) (p : PaidAfterDetermination) :=
  d.determination.stamp ≤ p.paid.stamp && p.paid.stamp ≤ (day90 d).stamp &&
    d.dulyFiled.any (fun s => p.paid.stamp < s.stamp || (p.paid.stamp == s.stamp && p.precedesClaimOnSameDay))
def claim547 (d : DeficiencyClaim) :=
  if determined d && timely d && !d.findingOfIntentionalFraudOrWillfulNonfiling then
    ((d.payments.filter (eligibleAfter d)).map (·.qualified561IfPaidInLiabilityYear)).sum
  else 0
def staysEverything (d : DeficiencyClaim) :=
  determined d && !d.inJeopardy && d.asOf.stamp ≤ (day120 d).stamp
def staysRemainder (d : DeficiencyClaim) :=
  determined d && timely d && d.disallowed.isNone

theorem fraud_blocks_deduction (d : DeficiencyClaim) (fraud : d.findingOfIntentionalFraudOrWillfulNonfiling) :
    claim547 d = 0 := by simp [claim547,fraud]
theorem filing_first_blocks_dividend (d : DeficiencyClaim) (p : PaidAfterDetermination) (filed : Date)
    (h : d.dulyFiled = some filed) (later : filed.stamp < p.paid.stamp) : eligibleAfter d p = false := by
  simp [eligibleAfter,h,show ¬p.paid.stamp < filed.stamp by omega,show p.paid.stamp ≠ filed.stamp by omega]

inductive ClaimQuestion where
  | relief547 (facts : DeficiencyClaim)
  deriving Repr, FromJson, ToJson

def claimPlan : ClaimQuestion → Plan Effect
  | .relief547 d =>
    let has := determined d
    let filed := has && timely d
    let amount := claim547 d
    let allowable := filed && !d.findingOfIntentionalFraudOrWillfulNonfiling
    let taken := d.appliedAgainstDeficiency ≤ amount
    let refund := allowable && taken && d.appliedAgainstDeficiency > 0 && d.overpaymentCentsAfterRelief > 0
    let anniversary := twoYears d
    ⟨"US:547",[
      [clause filed d.findingOfIntentionalFraudOrWillfulNonfiling (.dollars amount),
       clause allowable False (.instruction "Reduce PHC tax only. Compute interest, additions and assessable penalties independently."),
       clause (¬validRecord d ∨ ¬taken) False (.review "Check chronology and portion actually used.")],
      [clause allowable False (.date (d.dulyFiled.getD d.asOf))],
      [clause refund False (.cents d.overpaymentCentsAfterRelief),
       clause refund False (.instruction "Credit or refund without interest. Treat two years as remaining from determination.")],
      [clause has False (.date d.determination)],
      [clause (has ∧ d.legalBasis = .finalCourtDecision) False (.instruction "Final decision, judgment, decree or order.")],
      [clause (has ∧ d.legalBasis = .closingAgreement7121) False (.instruction "Closing agreement.")],
      [clause (has ∧ d.legalBasis = .bilateralRegulatoryAgreement) False (.instruction "Qualifying signed agreement.")],
      [clause has False (.date (day90 d)),clause allowable False (.dollars amount)],
      [clause (allowable ∧ taken) False (.dollars d.appliedAgainstDeficiency),
       clause (allowable ∧ taken) False (.instruction "Exclude used portion in year paid and succeeding dividend deductions.")],
      [clause (allowable ∧ taken) False (.instruction "Exclude used portion from §563(b) in preceding year.")],
      [clause has False (.date (day120 d)),clause has (timely d) (.dollars 0)],
      [clause (filed ∧ anniversary.valid) False (.date anniversary),
       clause filed False (.instruction "Suspend limitation on assessment and collection of deficiency, interest, additions and penalties for two years from determination."),
       clause (filed ∧ ¬anniversary.valid) False (.review "Determine the applicable anniversary.")],
      [clause has False (.instruction "Apply collection stays to the established deficiency.")],
      [clause (has ∧ d.asOf.stamp ≤ (day120 d).stamp) d.inJeopardy
        (.instruction "Stay collection of the deficiency, interest, additions and penalties.")],
      [clause (staysRemainder d) False (.instruction "Stay collection of unreduced deficiency pending disallowance."),
       clause (filed ∧ d.disallowed.isSome) (staysEverything d)
        (.cents (d.disallowed.map Prod.snd |>.getD 0))],
      [clause (staysEverything d ∨ staysRemainder d) False (.instruction "No distraint or court collection for amounts within the stay.")],
      [clause (has ∧ d.findingOfIntentionalFraudOrWillfulNonfiling) False (.dollars 0)]]⟩

abbrev deficiencyDividendsRule := readPlan claimPlan
theorem deficiencyDividends_cases (k : String) (q : ClaimQuestion) (v : Judgments Effect) :
    resolve (deficiencyDividendsRule k) q = some v ↔ permits (deficiencyDividendsRule k) q v :=
  prescribed_effect _ _ _

def paymentAndClaim (payment claim : Nat) : DeficiencyClaim :=
  ⟨.closingAgreement7121,true,false,⟨2025,1,1⟩,
    [⟨⟨2025,4,payment⟩,50000,false⟩],some ⟨2025,5,claim⟩,0,0,false,none,⟨2025,5,2⟩⟩

set_option maxRecDepth 100000 in
theorem both_deadlines_required :
    claim547 (paymentAndClaim 1 1) = 50000 ∧ claim547 (paymentAndClaim 2 1) = 0 ∧
    claim547 (paymentAndClaim 1 2) = 0 ∧ staysRemainder (paymentAndClaim 1 1) ∧
    ¬staysEverything (paymentAndClaim 1 1) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
