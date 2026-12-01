import TaxLaw.StatutoryCases
import TaxLaw.TextReading

/-! California, assessments and determinations for tax year 2025.
    Input amounts are cents. Penalty amounts are hundredths of a cent
    before collection rounding, relief and assessment of interest. -/
namespace TaxLaw.CaliforniaPenalties
open StatutoryCheck CheckCalifornia

/-- Count only the portion found to result from the reason in this
    particular statute. Causation and the required standard of proof
    must be established for each finding. -/
def attributable (k : DeficiencyPenalty) (item : Nat × Fault) : Nat :=
  let f := item.2
  let disregard := f.intentionalDisregardOfPartOrAuthorizedRules || f.negligentOrNeglectful
  let taxed := f.intentToEvadeTax || f.fraud
  let reason := match k with
    | .careless => disregard
    | .fraudulent => f.otherIntentToEvadePartOrRules || taxed
    | .fraudulentTax => taxed
    | .proposed12422 => disregard && !(f.fraud || f.intentToDefraud)
    | .proposed12423 => true
    | .insurerFraud => f.fraud
  if reason then item.1 else 0

theorem any_positive_part (k : DeficiencyPenalty) (xs : List (Nat × Fault)) :
    (xs.map (attributable k)).sum > 0 ↔
      xs.any (fun (n, f) => n > 0 && culpable k f) := by
  have one (t : Nat × Fault) :
      attributable k t > 0 ↔ t.1 > 0 ∧ culpable k t.2 := by
    cases k <;> simp [attributable, culpable] <;> grind
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.any_cons, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ← one, ← ih]
    omega

/-- The liable part triggers the penalty. The percentage applies to the
    entire amount of this determination. For insurers the proposal and
    the absence of intent to defraud have their own roles. -/
def assessedAnswer (p : Account) (k : DeficiencyPenalty) (x : DeficiencyNotice) :
    Option PenaltyAmount :=
  let xs := x.deficiencyComponentsCents
  let part := (xs.map (attributable k)).sum
  let due := match k with
    | .proposed12423 => x.commissionerProposalSection == some 12423
    | .proposed12422 => part > 0 && x.commissionerProposalSection == some 12422
    | _ => decide (part > 0)
  if x.determinationOrAssessmentMade && p == x.account && due then
    let rate := match k with
      | .fraudulent | .fraudulentTax | .insurerFraud => 25
      | _ => 10
    let caution := x.firstSalesAudit && !x.evidenceExcludesGoodFaithReasonableReportingBelief
    some ⟨(xs.map Prod.fst).sum * rate, k == .insurerFraud,
      caution && k == .careless && p == .sales⟩
  else none

theorem assessment_result (p : Account) (k : DeficiencyPenalty) (x : DeficiencyNotice) :
    misconductRun p k x = TextReading.conclude (assessedAnswer p k x) := by
  unfold TextReading.conclude
  have active := any_positive_part k x.deficiencyComponentsCents
  cases k <;> simp [assessedAnswer, ordinaryWhen, misconductRun, Nat.mul_comm] <;> grind

/-- Regulation 1703(c)(3) and CDTFA Audit Manual 0511.00.
    A single deficiency determination in a single sales-tax audit
    period. No competing §§6597, 7155 or separate no-return case.
    Apply the usual first-audit treatment. -/
def salesAssessment (x : DeficiencyNotice) : Nat :=
  match misconductRun .sales .fraudulent x, misconductRun .sales .careless x with
  | .ordinary a, _ => a.hundredthsOfCent
  | _, .ordinary b => if b.regulation1703GenerallyOmitOnFirstAudit then 0 else b.hundredthsOfCent
  | _, _ => 0

theorem same_sales_period (x : DeficiencyNotice) :
    let parts := x.deficiencyComponentsCents
    let whole := (parts.map Prod.fst).sum
    salesAssessment x =
      if x.account ≠ .sales ∨ ¬x.determinationOrAssessmentMade then 0
      else if (parts.map (attributable .fraudulent)).sum > 0 then 25 * whole
      else if (parts.map (attributable .careless)).sum > 0 ∧
        (¬x.firstSalesAudit ∨ x.evidenceExcludesGoodFaithReasonableReportingBelief)
        then 10 * whole else 0 := by
  simp only [salesAssessment, assessment_result, TextReading.conclude, assessedAnswer]
  simp
  grind

/-- Exactly one cent is linked to the finding in an $8,900 deficiency. -/
def salesFinding (flag : Fault) (first evidence : Bool) : DeficiencyNotice :=
  ⟨.sales, true, none, [(1, flag), (889999, noFault)], first, evidence⟩

theorem one_cent_on_a_return :
    let careless := {noFault with negligentOrNeglectful := true}
    let both := {careless with fraud := true}
    salesAssessment (salesFinding careless true false) = 0 ∧
    salesAssessment (salesFinding careless true true) = 8900000 ∧
    salesAssessment (salesFinding both true true) = 22250000 ∧
    salesAssessment (salesFinding noFault false false) = 0 := by
  decide +kernel

/-- One determination for an omitted required filing. The cause findings
    must concern that omission. Amounts exclude all penalties. -/
def missedFiling (x : OmittedFiling) : Bool :=
  decide (x.requiredReturnOrReport ≠ .filed ∧ x.requiredReturnOrReport ≠ .notRequired ∧
    (x.account = .motorFuel → x.party = .supplier) ∧ (x.account = .useFuel → x.party = .user))

/-- §§7660, 7662, 60301, 60303 use tax alone. For the other seven
    the input identifies all nonpenalty amounts in the assessed base. -/
def omissionPrincipal (x : OmittedFiling) : Nat :=
  if x.account = .motorFuel ∨ x.account = .diesel then x.assessedTaxOrFeeCents
  else x.assessedTaxOrFeeCents + x.otherNonPenaltyAmountRequiredCents

def aggravatedOmission (x : OmittedFiling) : Bool :=
  let taxEvasion := x.cause.fraud || x.cause.intentToEvadeTax
  if x.account = .motorFuel ∨ x.account = .diesel then
    x.requiredReturnOrReport == .neglectedOrRefused && taxEvasion
  else if x.account = .cigarettes ∨ x.account = .useFuel then taxEvasion
  else x.cause.otherIntentToEvadePartOrRules || taxEvasion

/-- The §30224 question here concerns a required report. A vendor
    under §8735 has the statutory user role. The joint calculation
    below distinguishes these facts from a return alone. -/
def nonfilingAnswer (p : Account) (n : Nat) (x : OmittedFiling) : Option NonfilingAddition :=
  if x.account = p ∧ missedFiling x ∧ aggravatedOmission x then
    some ⟨(100 * omissionPrincipal x) / 4,n⟩
  else none

theorem nonfiling_result (p : Account) (n : Nat) (x : OmittedFiling) :
    nonfilingRun p n x = TextReading.conclude (nonfilingAnswer p n x) := by
  unfold TextReading.conclude
  have statuses : (x.requiredReturnOrReport ≠ .filed ∧ x.requiredReturnOrReport ≠ .notRequired) ↔
      x.requiredReturnOrReport = .failed ∨ x.requiredReturnOrReport = .neglectedOrRefused := by
    cases x.requiredReturnOrReport <;> simp
  rw [nonfiling_agrees]
  simp only [nonfilingLaw, nonfilingAnswer]
  split <;> simp [effectLaw, missedFiling, aggravatedOmission, omissionPrincipal] at * <;> grind

/-- Identify the statutory document and role from the filing record.
    For cigarettes, use tobaccoReport if a required report was missed,
    even if the same document was also a return. -/
inductive OmittedPaper where
  | taxReturn | tobaccoReport | vendor8735Return | oilFeepayerReturn
  deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson

def nonfilingBaseRTC : Account → OmittedPaper → Option Nat
  | .sales, .taxReturn => some 6511
  | .cigarettes, .tobaccoReport | .cigarettes, .taxReturn => some 30221
  | .timber, .taxReturn => some 38421
  | .energy, .taxReturn => some 40081
  | .emergencyPhone, .taxReturn => some 41080
  | .useFuel, .taxReturn | .useFuel, .vendor8735Return => some 8801
  | .motorFuel, .taxReturn => some 7660
  | .diesel, .taxReturn => some 60301
  | .oil, .oilFeepayerReturn => some 46251
  | _, _ => none

def filerRole (paper : OmittedPaper) (x : OmittedFiling) :=
  if paper = .vendor8735Return then {x with party := .user} else x

/-- Exact hundredths of a cent, before relief or currency rounding.
    Section 30221 mentions both forms. Section 30224 says "report".
    The audit manual does not resolve the return-only interpretation. -/
structure NonfilingBill where
  baseRTC : Nat
  basic : Nat
  fraudAddition : Nat
  additionalIfReturnIsReport : Option Nat
  deriving Repr, DecidableEq, Lean.ToJson

/-- Requires an estimate and determination under the cited base section.
    For sales, separately check evidence under Reg. 1703 and competing
    penalties for the same acts and periods under §§7155, 6514.1, 6597. -/
def nonfilingBill (paper : OmittedPaper) (facts : OmittedFiling) : Option NonfilingBill := do
  let x := filerRole paper facts
  let sectionNumber ← nonfilingBaseRTC x.account paper
  guard (missedFiling x)
  let ten := 10 * omissionPrincipal x
  match nonfilingRun x.account sectionNumber x with
  | .outside => return ⟨sectionNumber,ten,0,none⟩
  | .ordinary a =>
    if x.account = .cigarettes ∧ paper = .taxReturn then
      return ⟨sectionNumber,ten,0,some a.additionalHundredthsOfCent⟩
    else return ⟨sectionNumber,ten,a.additionalHundredthsOfCent,none⟩
  | _ => none

/-- The pair gives the textual total and, when disputed, the total
    conditional on applying §30224 to the tobacco return alone. -/
def NonfilingBill.totals (b : NonfilingBill) : Nat × Option Nat :=
  let fixed := b.basic + b.fraudAddition
  (fixed,b.additionalIfReturnIsReport.map (fixed + ·))

theorem nonfiling_totals (paper : OmittedPaper) (facts : OmittedFiling) :
    let x := filerRole paper facts
    let principal := omissionPrincipal x
    (nonfilingBill paper facts).map NonfilingBill.totals =
      if (nonfilingBaseRTC x.account paper).isNone ∨ ¬missedFiling x then none
      else if ¬aggravatedOmission x then some (10*principal,none)
      else if x.account = .cigarettes ∧ paper = .taxReturn then
        some (10*principal,some (35*principal))
      else some (35*principal,none) := by
  intro x principal
  simp only [nonfilingBill, nonfiling_result, TextReading.conclude, nonfilingAnswer,
    ← show x = filerRole paper facts from rfl]
  cases nonfilingBaseRTC x.account paper <;> cases missedFiling x <;>
    cases aggravatedOmission x <;> simp [guard, NonfilingBill.totals, principal]
  split <;> simp [NonfilingBill.totals] <;> omega

/-- Audit Manual §0511.05 example 3. An unlicensed distributor or
    unlicensed diesel supplier with tax determined on the whole amount,
    no waiver. Positive tax only (§60361(b) has a separate rule). -/
def unlicensedNonfiling (paper : OmittedPaper) (x : OmittedFiling) : Option (Nat × Option Nat) := do
  guard (x.assessedTaxOrFeeCents > 0 && (x.account == .cigarettes || x.account == .diesel))
  let bill ← nonfilingBill paper x
  let license := max 5000000 (25*x.assessedTaxOrFeeCents)
  return (bill.totals.1 + license,bill.totals.2.map (· + license))

def fraudOmission (p : Account) (cents : Nat) : OmittedFiling :=
  let role := if p = .motorFuel ∨ p = .diesel then OmissionParty.supplier else .other
  ⟨p,role,.neglectedOrRefused,{noFault with fraud := true},cents,0⟩

theorem positive_diesel_unlicensed (cents : Nat) (positive : 0 < cents) :
    unlicensedNonfiling .taxReturn (fraudOmission .diesel cents) =
      some (if cents ≥ 200000 then 60*cents else 35*cents + 5000000,none) := by
  simp [guard, unlicensedNonfiling, nonfilingBill, nonfiling_result, TextReading.conclude, nonfilingAnswer,
    NonfilingBill.totals, fraudOmission, positive, filerRole, nonfilingBaseRTC,
    missedFiling, omissionPrincipal, aggravatedOmission]
  split <;> omega

theorem manual_8900 :
    let diesel := fraudOmission .diesel 890000
    let tobacco := fraudOmission .cigarettes 890000
    nonfilingBill .taxReturn diesel = some ⟨60301,8900000,22250000,none⟩ ∧
    unlicensedNonfiling .taxReturn diesel = some (53400000,none) ∧
    unlicensedNonfiling .tobaccoReport tobacco = some (53400000,none) ∧
    nonfilingBill .taxReturn tobacco = some ⟨30221,8900000,0,some 22250000⟩ ∧
    unlicensedNonfiling .taxReturn tobacco = some (31150000,some 53400000) := by decide +kernel

theorem filing_roles_and_bases :
    let vendor := fraudOmission .useFuel 500000
    let supplier := {fraudOmission .motorFuel 500000 with otherNonPenaltyAmountRequiredCents := 50000}
    nonfilingBill .taxReturn vendor = none ∧
    nonfilingBill .vendor8735Return vendor = some ⟨8801,5000000,12500000,none⟩ ∧
    nonfilingBill .taxReturn supplier = some ⟨7660,5000000,12500000,none⟩ ∧
    nonfilingBill .taxReturn {supplier with requiredReturnOrReport := .failed} =
      some ⟨7660,5000000,0,none⟩ ∧
    nonfilingBill .oilFeepayerReturn {supplier with account := .oil} =
      some ⟨46251,5500000,13750000,none⟩ := by decide +kernel

/-- One year and one deficiency, before offsets and interest. For an insurer,
the prior amount is both disclosed and assessed. For a surplus line broker
it is the amount disclosed. An estimate uses all available information.
It follows either no demand or a mailed demand that went unanswered. -/
inductive InsuranceRecord where
  | examined (priorCents correctCents : Nat)
  | unfiled (estimateCents : Option Nat)
  deriving Repr, Lean.ToJson, Lean.FromJson

/-- The Commissioner must submit the basis and computation to the board
in writing. A missing return alone does not establish an estimate. -/
def insuranceProposal : InsuranceRecord → Option (Nat × Nat)
  | .examined prior due => if prior < due then some (12422, due - prior) else none
  | .unfiled amount => amount.map (fun n => (12423, n))

theorem insurance_proposal_basis (r : InsuranceRecord) (article base : Nat) :
    insuranceProposal r = some (article, base) ↔
      (article = 12422 ∧ 0 < base ∧ ∃ prior, r = .examined prior (prior + base)) ∨
      (article = 12423 ∧ r = .unfiled (some base)) := by
  cases r with
  | examined prior due => simp [insuranceProposal]; omega
  | unfiled amount => cases amount <;> simp [insuranceProposal] <;> grind

-- Findings must concern the untimely return or payment. Insurer status
-- under §12003 is separate from acting solely as a surplus line broker.
structure InsuranceExcuse where
  insurer : Bool := false
  swornFactualStatementFiled : Bool := false
  reasonableCauseFound : Bool := false
  outsideControlFound : Bool := false
  ordinaryCareFound : Bool := false
  noWillfulNeglectFound : Bool := false
  boardGrantedRelief : Bool := false
  deriving Repr, Lean.ToJson, Lean.FromJson

def insuranceWaiver (article : Nat) (e : InsuranceExcuse) : Bool :=
  [12258, 12287, 12631, 12632, 12633].contains article &&
    e.insurer && e.swornFactualStatementFiled && e.reasonableCauseFound &&
    e.outsideControlFound && e.ordinaryCareFound && e.noWillfulNeglectFound && e.boardGrantedRelief

theorem insurance_relief_scope (article : Nat) (e : InsuranceExcuse) :
    insuranceWaiver article e ↔
      e.boardGrantedRelief ∧ e.insurer ∧ e.swornFactualStatementFiled ∧
      e.reasonableCauseFound ∧ e.outsideControlFound ∧ e.ordinaryCareFound ∧
      e.noWillfulNeglectFound ∧
      (article = 12258 ∨ article = 12287 ∨ 12631 ≤ article ∧ article ≤ 12633) := by
  simp [insuranceWaiver]; grind

-- Amounts retain the original rule's hundredths of one cent.
structure InsuranceCharges where
  omitted12633 : Nat
  negligence12634 : Nat
  fraud12635 : Nat
  deriving Repr, Lean.ToJson, DecidableEq

def insuranceCharges (r : InsuranceRecord) (assessedOnWrittenProposal : Bool)
    (parts : List (Nat × Fault)) (e : InsuranceExcuse := {}) : Option InsuranceCharges := do
  let (article, base) ← insuranceProposal r
  guard (assessedOnWrittenProposal && (parts.map Prod.fst).sum == base)
  let notice : DeficiencyNotice := ⟨.insurance, true, some article, parts, false, false⟩
  let amount := fun k => match misconductRun .insurance k notice with
    | .ordinary p => p.hundredthsOfCent
    | _ => 0
  return ⟨if insuranceWaiver 12633 e then 0 else amount .proposed12423,
    amount .proposed12422, amount .insurerFraud⟩

/-- §12635 expressly adds to other applicable penalties. Mixed §12422
components require deciding whether "without intent to defraud" in §12634
applies to the careless component or to the deficiency as a whole. -/
def insuranceTotal (r : InsuranceRecord) (assessedOnWrittenProposal : Bool)
    (parts : List (Nat × Fault)) (e : InsuranceExcuse := {}) : Option Nat := do
  let v ← insuranceCharges r assessedOnWrittenProposal parts e
  let intent := parts.any fun (n, f) => n > 0 && (f.fraud || f.intentToDefraud)
  if v.negligence12634 > 0 && intent then none
  else some (v.omitted12633 + v.negligence12634 + v.fraud12635)

theorem insurance_assessment_ready (r : InsuranceRecord) (made : Bool)
    (parts : List (Nat × Fault)) (e : InsuranceExcuse) :
    (insuranceCharges r made parts e).isSome ↔
      made ∧ ∃ article, insuranceProposal r = some (article, (parts.map Prod.fst).sum) := by
  cases h : insuranceProposal r with
  | none => simp [insuranceCharges, h]
  | some a =>
    obtain ⟨k, b⟩ := a
    by_cases ok : made ∧ (parts.map Prod.fst).sum = b <;>
      simp [insuranceCharges, h, guard, ok, failure] <;> grind

theorem insurance_assessed_amounts (r : InsuranceRecord) (article base : Nat)
    (parts : List (Nat × Fault)) (e : InsuranceExcuse)
    (proposal : insuranceProposal r = some (article, base))
    (reconcile : (parts.map Prod.fst).sum = base) :
    let careless := parts.any fun (n,f) =>
      n != 0 && (f.intentionalDisregardOfPartOrAuthorizedRules || f.negligentOrNeglectful) &&
        !(f.intentToDefraud || f.fraud)
    let fraud := parts.any fun (n,f) => n != 0 && f.fraud
    insuranceCharges r true parts e = some
      ⟨if article = 12423 ∧ ¬insuranceWaiver 12633 e then 10 * base else 0,
       if article = 12422 ∧ careless then 10 * base else 0,
       if fraud then 25 * base else 0⟩ := by
  intro careless fraud
  have nc : (parts.any fun (n,f) => n > 0 && culpable .proposed12422 f) = careless := by
    unfold careless
    apply congrArg parts.any
    funext ⟨n, f⟩
    rw [Bool.eq_iff_iff]
    simp [culpable]; grind
  have nf : (parts.any fun (n,f) => n > 0 && culpable .insurerFraud f) = fraud := by
    unfold fraud
    apply congrArg parts.any
    funext ⟨n, f⟩
    rw [Bool.eq_iff_iff]
    simp [culpable]; omega
  simp [insuranceCharges, proposal, reconcile, guard, misconductRun, ordinaryWhen, nc, nf]
  grind only

theorem insurance_fraud_on_estimate (base : Nat) (parts : List (Nat × Fault))
    (e : InsuranceExcuse) (sum : (parts.map Prod.fst).sum = base)
    (f : ∃ z ∈ parts, z.2.fraud ∧ 0 < z.1) :
    insuranceTotal (.unfiled (some base)) true parts e =
      some ((if insuranceWaiver 12633 e then 25 else 35) * base) := by
  unfold insuranceTotal
  rw [insurance_assessed_amounts _ 12423 base parts e rfl sum]
  simp [List.any_eq_true]
  grind

theorem insurance_mixed_components (r : InsuranceRecord) (made : Bool)
    (parts : List (Nat × Fault)) (e : InsuranceExcuse) (v : InsuranceCharges)
    (assessed : insuranceCharges r made parts e = some v) :
    insuranceTotal r made parts e = none ↔ 0 < v.negligence12634 ∧
      ∃ z ∈ parts, 0 < z.1 ∧ (z.2.intentToDefraud ∨ z.2.fraud) := by
  simp [insuranceTotal, assessed, List.any_eq_true]
  grind

theorem insurance_causal_boundaries :
    let fraud := {noFault with fraud := true, intentToDefraud := true}
    let care := {noFault with negligentOrNeglectful := true}
    let estimate := InsuranceRecord.unfiled (some 10000)
    let checked := InsuranceRecord.examined 50000 60000
    let excuse : InsuranceExcuse := ⟨true,true,true,true,true,true,true⟩
    insuranceCharges estimate true [(1,fraud),(9999,noFault)] = some ⟨100000,0,250000⟩ ∧
    insuranceCharges checked true [(0,fraud),(10000,care)] excuse = some ⟨0,100000,0⟩ ∧
    insuranceTotal checked true [(1,fraud),(9999,care)] = none ∧
    insuranceTotal checked true [(1,{fraud with fraud := false}),(9999,care)] = none ∧
    insuranceTotal checked true [(10000,{care with intentToDefraud := true})] = some 0 ∧
    insuranceCharges estimate true [(10000,noFault)] excuse = some ⟨0,0,0⟩ ∧
    insuranceCharges estimate true [(10000,noFault)] {excuse with boardGrantedRelief := false} =
      some ⟨100000,0,0⟩ ∧
    insuranceCharges checked true [(9999,care)] = none := by decide +kernel

open TextReading

/-- Counts for these official paragraphs are in the ordered body of
    the particular California version. The answers operate on a
    completed determination or on the filing identified by the
    statute. The facts in a different account do not trigger it.
    The percentages are computed before separate relief or rounding. -/
def assessmentReading (p : Account) (test : DeficiencyPenalty) (words : String) :
    Reading DeficiencyNotice PenaltyAmount :=
  ⟨[words], assessedAnswer p test⟩

def nonfilingReading (p : Account) (baseSection : Nat) (words : String) :
    Reading OmittedFiling NonfilingAddition :=
  ⟨[words], nonfilingAnswer p baseSection⟩

theorem rtc6484 : Confirms StatutoryCases.«CA:6484@RTC6484.194136»
    ⟨"CA:6484@RTC6484.194136", "c4fedc2b37ec2c197df95ede1bb2c438849ac0eeef9661853eb39abc881a8c76"⟩
    (assessmentReading .sales .careless
      "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 per cent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .sales .careless⟩

theorem rtc6485 : Confirms StatutoryCases.«CA:6485@RTC6485.194136»
    ⟨"CA:6485@RTC6485.194136", "d9d6dd928586530814bd7a009bc6263d61267f54f1dfdc02395dd20b2a1af589"⟩
    (assessmentReading .sales .fraudulent
      "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 per cent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .sales .fraudulent⟩

theorem rtc6514 : Confirms StatutoryCases.«CA:6514@RTC6514.1941247»
    ⟨"CA:6514@RTC6514.1941247", "9e08aba5efec274d4473cf3b685b60d5f10383b9439c48161ac8b2eb31e4de47"⟩
    (nonfilingReading .sales 6511
      "If the failure of any person to file a return is due to fraud or an intent to evade this part or rules and regulations, a penalty of 25 per cent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the 10 per cent penalty provided in Section 6511.") :=
  ⟨rfl, rfl, nonfiling_result .sales 6511⟩

theorem rtc7662 : Confirms StatutoryCases.«CA:7662@RTC7662.2000105312»
    ⟨"CA:7662@RTC7662.2000105312", "9f2dc979d69ce6c25871873683fff94a53f03be0c975ce9375e9a4d66a6dce03"⟩
    (nonfilingReading .motorFuel 7660
      "If the neglect or refusal of a supplier to file a return is due to fraud or intent to evade the tax, a penalty of 25 percent of the tax shall be added thereto in addition to the 10 percent penalty provided in Section 7660.") :=
  ⟨rfl, rfl, nonfiling_result .motorFuel 7660⟩

theorem rtc7672 : Confirms StatutoryCases.«CA:7672@RTC7672.2000105312»
    ⟨"CA:7672@RTC7672.2000105312", "72e9e1ec79a0cf56f45751131dc39511089983fb701e7aa39258041795e8e4f9"⟩
    (assessmentReading .motorFuel .careless
      "If any part of the deficiency for which a deficiency determination is made is due to neglect or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .motorFuel .careless⟩

theorem rtc7673 : Confirms StatutoryCases.«CA:7673@RTC7673.2000105312»
    ⟨"CA:7673@RTC7673.2000105312", "52aa278e25bd01f60caea7667559ff76d8bf522d544f1a10768cce1d874618ab"⟩
    (assessmentReading .motorFuel .fraudulentTax
      "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade the tax, a penalty of 25 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .motorFuel .fraudulentTax⟩

theorem rtc8779 : Confirms StatutoryCases.«CA:8779@RTC8779.19572129»
    ⟨"CA:8779@RTC8779.19572129", "f20d9c3fd8b485231bd65c1528e115305767b4bd32743f566f33b185455a59cb"⟩
    (assessmentReading .useFuel .careless
      "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or the rules and regulations adopted under this part, a penalty of 10 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .useFuel .careless⟩

theorem rtc8780 : Confirms StatutoryCases.«CA:8780@RTC8780.19572129»
    ⟨"CA:8780@RTC8780.19572129", "77a2bf1b01d74ba5b73b9f702480536cecbc2c7a060a01db510be1f01c79d236"⟩
    (assessmentReading .useFuel .fraudulent
      "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or the rules and regulations adopted under this part, a penalty of 25 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .useFuel .fraudulent⟩

theorem rtc8804 : Confirms StatutoryCases.«CA:8804@RTC8804.1963556»
    ⟨"CA:8804@RTC8804.1963556", "8ea7bb7bf1a6be49913aa115e4328d946623038b5b1c2c1954041439af30c874"⟩
    (nonfilingReading .useFuel 8801
      "If the failure of a user to file a return is due to fraud or an intent to evade the tax, a penalty of 25 percent of the amount required to be paid by the user, exclusive of penalties, shall be added thereto in addition to the 10-percent penalty provided in Section 8801.") :=
  ⟨rfl, rfl, nonfiling_result .useFuel 8801⟩

theorem rtc12633 : Confirms StatutoryCases.«CA:12633@RTC12633.1961740»
    ⟨"CA:12633@RTC12633.1961740", "85851c26347321e542e7da62cfa3e294f1fa78c737ab0aab486226139854cf6f"⟩
    (assessmentReading .insurance .proposed12423
      "When a deficiency assessment is made on the basis of a proposal submitted by the commissioner pursuant to Section 12423 a penalty of 10 percent of the amount of the deficiency assessment shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .insurance .proposed12423⟩

theorem rtc12634 : Confirms StatutoryCases.«CA:12634@RTC12634.1961740»
    ⟨"CA:12634@RTC12634.1961740", "da114e654253f8ea1fc8c57367f35a618cb6144caa7b9ce4fb375429713aae72"⟩
    (assessmentReading .insurance .proposed12422
      "When a deficiency assessment is made on the basis of a proposal submitted by the commissioner pursuant to Section 12422 and any part of the deficiency is due to negligence or intentional disregard of this part or rules and regulation adopted to implement this part but without intent to defraud, a penalty of 10 percent of the amount of the deficiency assessment shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .insurance .proposed12422⟩

theorem rtc12635 : Confirms StatutoryCases.«CA:12635@RTC12635.1961740»
    ⟨"CA:12635@RTC12635.1961740", "b64984fef65d78dd80d42e93ae47e66f27fd7eeade93495db87fb747053358c6"⟩
    (assessmentReading .insurance .insurerFraud
      "If any part of a deficiency for which a deficiency assessment is made is due to fraud, a penalty of 25 percent of the amount of the deficiency assessment in addition to any other penalties shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .insurance .insurerFraud⟩

theorem rtc30204 : Confirms StatutoryCases.«CA:30204@RTC30204.19591040»
    ⟨"CA:30204@RTC30204.19591040", "04c35a8550425c88a836b057734f66a1e2a817ec6511de58535219384788648d"⟩
    (assessmentReading .cigarettes .careless
      "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or the rules and regulations adopted under this part, a penalty of 10 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .cigarettes .careless⟩

theorem rtc30205 : Confirms StatutoryCases.«CA:30205@RTC30205.19591040»
    ⟨"CA:30205@RTC30205.19591040", "78a88f9f10d259d1fca0121a466ba88af0b6aa889c094a92b7e5ac67d27df8ab"⟩
    (assessmentReading .cigarettes .fraudulent
      "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or the rules and regulations adopted under this part, a penalty of 25 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .cigarettes .fraudulent⟩

theorem rtc30224 : Confirms StatutoryCases.«CA:30224@RTC30224.19591040»
    ⟨"CA:30224@RTC30224.19591040", "0fe8f47001dbafe6b133d84885717a0c24ab9da1ca554c31e476334f7d4bae8d"⟩
    (nonfilingReading .cigarettes 30221
      "If the failure of a person to file a report is due to fraud or an intent to evade the tax, a penalty of 25 percent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the 10 percent penalty provided in Section 30221.") :=
  ⟨rfl, rfl, nonfiling_result .cigarettes 30221⟩

theorem rtc38414 : Confirms StatutoryCases.«CA:38414@RTC38414.1976176»
    ⟨"CA:38414@RTC38414.1976176", "ae6a522655481bda58ff7a371231a817f0000e5189193cd17c458ce574e269c1"⟩
    (assessmentReading .timber .careless
      "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .timber .careless⟩

theorem rtc38415 : Confirms StatutoryCases.«CA:38415@RTC38415.1976176»
    ⟨"CA:38415@RTC38415.1976176", "84f9a56d8707e2423829a348f5f683cc5dcb58f2395afa598a4135a8dc9b4861"⟩
    (assessmentReading .timber .fraudulent
      "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .timber .fraudulent⟩

theorem rtc38424 : Confirms StatutoryCases.«CA:38424@RTC38424.1976176»
    ⟨"CA:38424@RTC38424.1976176", "8f066f2ff83b0a7f59246d4c83c70d364a4bb49e16efbff833379f72be17e57d"⟩
    (nonfilingReading .timber 38421
      "If the failure of any person to file a return is due to fraud or an intent to evade this part or rules and regulations, a penalty of 25 percent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the 10 percent penalty provided in Section 38421.") :=
  ⟨rfl, rfl, nonfiling_result .timber 38421⟩

theorem rtc40074 : Confirms StatutoryCases.«CA:40074@RTC40074.1974991»
    ⟨"CA:40074@RTC40074.1974991", "04cc842dde221eb61e042e19910e24850a2b41879d0ba2964eadf2a6bc8595a8"⟩
    (assessmentReading .energy .careless
      "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .energy .careless⟩

theorem rtc40075 : Confirms StatutoryCases.«CA:40075@RTC40075.1974991»
    ⟨"CA:40075@RTC40075.1974991", "517cb327446c2004d23f41e353d725fa9a41534464baeb08ac9e497c9e65bb53"⟩
    (assessmentReading .energy .fraudulent
      "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 percent of the amount of the determintion shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .energy .fraudulent⟩

theorem rtc40084 : Confirms StatutoryCases.«CA:40084@RTC40084.1974991»
    ⟨"CA:40084@RTC40084.1974991", "e07b5d857a57a539acd0268d9b882e21956cfedb89151bc7f1b05abe41ffcffa"⟩
    (nonfilingReading .energy 40081
      "If the failure of any person to file a return is due to fraud or an intent to evade this part or rules and regulations, a penalty of 25 percent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the 10 percent penalty provided in Section 40081.") :=
  ⟨rfl, rfl, nonfiling_result .energy 40081⟩

theorem rtc41073 : Confirms StatutoryCases.«CA:41073@RTC41073.202143280»
    ⟨"CA:41073@RTC41073.202143280", "fe293ae12db522b686ae90bf9b2e97d57335b8c941f8893d98d388dcdab495cf"⟩
    (assessmentReading .emergencyPhone .careless
      "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .emergencyPhone .careless⟩

theorem rtc41074 : Confirms StatutoryCases.«CA:41074@RTC41074.202143281»
    ⟨"CA:41074@RTC41074.202143281", "7b71dd652e87e0b947e0d319a07a4dd2fcab6b839f70b34ed028b578942ca3c8"⟩
    (assessmentReading .emergencyPhone .fraudulent
      "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .emergencyPhone .fraudulent⟩

theorem rtc41083 : Confirms StatutoryCases.«CA:41083@RTC41083.202143286»
    ⟨"CA:41083@RTC41083.202143286", "35562de680df7d7ac95cff9581c68e196dd1598621f6640bcaf092756a780012"⟩
    (nonfilingReading .emergencyPhone 41080
      "If the failure of any person to file a return is due to fraud or an intent to evade this part or rules and regulations, a penalty of 25 percent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the penalty provided in Section 41080.") :=
  ⟨rfl, rfl, nonfiling_result .emergencyPhone 41080⟩

theorem rtc46254 : Confirms StatutoryCases.«CA:46254@RTC46254.19913006»
    ⟨"CA:46254@RTC46254.19913006", "909325d2c26edb0f18d8599e5386100db840d91c329f7b7227bf1f0b3f1865bb"⟩
    (nonfilingReading .oil 46251
      "If the failure of any person to file a return is due to fraud or an intent to evade this part or regulations adopted pursuant thereto, a penalty of 25 percent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the 10 percent penalty provided in Section 46251.") :=
  ⟨rfl, rfl, nonfiling_result .oil 46251⟩

theorem rtc60303 : Confirms StatutoryCases.«CA:60303@RTC60303.199491217»
    ⟨"CA:60303@RTC60303.199491217", "bc4928f296276dd1c127fd698d42caa50489268c52520e7e4004474a311a3f19"⟩
    (nonfilingReading .diesel 60301
      "If the neglect or refusal of a person to file a return is due to fraud or intent to evade the tax, a penalty of 25 percent of the tax shall be added thereto in addition to the 10-percent penalty provided in Section 60301.") :=
  ⟨rfl, rfl, nonfiling_result .diesel 60301⟩

theorem rtc60312 : Confirms StatutoryCases.«CA:60312@RTC60312.199491217»
    ⟨"CA:60312@RTC60312.199491217", "c5ca53f503b6698b9c98b8539ddc65e77b80a40f1a8878a197107bfe50bdba9e"⟩
    (assessmentReading .diesel .careless
      "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .diesel .careless⟩

theorem rtc60313 : Confirms StatutoryCases.«CA:60313@RTC60313.199491217»
    ⟨"CA:60313@RTC60313.199491217", "76424c45f3eb3cda5f3e3ab74cfc02af53802a8ce9ec90b8b99491721825e413"⟩
    (assessmentReading .diesel .fraudulentTax
      "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade the tax, a penalty of 25 percent of the amount of the determination shall be added thereto.") :=
  ⟨rfl, rfl, assessment_result .diesel .fraudulentTax⟩

#print axioms any_positive_part
#print axioms assessment_result
#print axioms same_sales_period
#print axioms one_cent_on_a_return
#print axioms nonfiling_result
#print axioms nonfiling_totals
#print axioms positive_diesel_unlicensed
#print axioms manual_8900
#print axioms filing_roles_and_bases
#print axioms insurance_proposal_basis
#print axioms insurance_relief_scope
#print axioms insurance_assessment_ready
#print axioms insurance_assessed_amounts
#print axioms insurance_fraud_on_estimate
#print axioms insurance_mixed_components
#print axioms insurance_causal_boundaries
#print axioms rtc6484
#print axioms rtc6485
#print axioms rtc6514
#print axioms rtc7662
#print axioms rtc7672
#print axioms rtc7673
#print axioms rtc8779
#print axioms rtc8780
#print axioms rtc8804
#print axioms rtc12633
#print axioms rtc12634
#print axioms rtc12635
#print axioms rtc30204
#print axioms rtc30205
#print axioms rtc30224
#print axioms rtc38414
#print axioms rtc38415
#print axioms rtc38424
#print axioms rtc40074
#print axioms rtc40075
#print axioms rtc40084
#print axioms rtc41073
#print axioms rtc41074
#print axioms rtc41083
#print axioms rtc46254
#print axioms rtc60303
#print axioms rtc60312
#print axioms rtc60313

end TaxLaw.CaliforniaPenalties
