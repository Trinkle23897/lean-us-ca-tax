import TaxLaw.CheckAlternatives
import TaxLaw.WildfireReporting

namespace TaxLaw.CheckWildfire
open StatutoryCheck Disaster ExclusionLaw Lean

/-- P.L. 119-108 §3(c) tests the beginning of the taxable year. The
    declaration window in §139M(b) cannot bring §139M into force in 2025. -/
def currentCode (p : FirePayment) : Outcome AuthorizedAmount :=
  inYear p.taxYear (liftAnswer (from139M p) .ordinary .outside)

def codeLaw (p : FirePayment) (v : Outcome AuthorizedAmount) : Prop :=
  thisYear p.taxYear (fun y => y = .outside) v

theorem current_code_agrees (p : FirePayment) (v : Outcome AuthorizedAmount) :
    currentCode p = v ↔ codeLaw p v := by
  by_cases h : p.taxYear = 2025 <;>
    simp [currentCode, inYear, codeLaw, thisYear, from139M, h, liftAnswer, eq_comm]

def futureExclusion := rule codeLaw currentCode current_code_agrees (forestFire 2025)

structure Settlement where
  federal : FirePayment
  california : Claim
  deriving Repr, ToJson, FromJson

structure Difference where
  federalAuthority : Authority
  federalExclusionAndDoubleBenefitCap : Nat
  californiaRoutes : List Route
  californiaExclusion : Nat
  adjustmentFromFederal : Int
  deriving Repr, ToJson, DecidableEq

private def incomplete : Outcome Difference :=
  .needs "Check the date, declaration and nonoverlapping portions of the same 2025 payment."

def comparePayment (x : Settlement) : Outcome Difference :=
  let f := x.federal
  let c := x.california
  if f.taxYear != 2025 || c.taxYear != 2025 || c.amount != f.gross || !recorded f then incomplete
  else
    let u := federalFire f
    let s := excludedCA false c
    .ordinary ⟨instrument f, u, routes false c, s, (u:Int) - s⟩

def valid (x : Settlement) : Prop :=
  x.federal.taxYear = 2025 ∧ x.california.taxYear = 2025 ∧ x.federal.gross = x.california.amount ∧
    recorded x.federal

def paymentLaw (x : Settlement) (y : Outcome Difference) : Prop :=
  (¬valid x ∧ y = incomplete) ∨ (valid x ∧ ∃ v : Difference, y = .ordinary v ∧
    v.federalAuthority = .publicLaw118_148 ∧
    DisasterYear x.federal ⟨v.federalAuthority, v.federalExclusionAndDoubleBenefitCap⟩ ∧
    v.californiaRoutes = routes false x.california ∧
    ((∃ r, Requirements false r x.california) → v.californiaExclusion = x.california.amount) ∧
    ((∀ r, ¬Requirements false r x.california) → v.californiaExclusion = 0) ∧
    v.adjustmentFromFederal + v.californiaExclusion = (v.federalExclusionAndDoubleBenefitCap:Int))

theorem separate_sources (x : Settlement) (y : Outcome Difference) :
    comparePayment x = y ↔ paymentLaw x y := by
  by_cases h : valid x
  · obtain ⟨yr,cy,amount,rec⟩ := h
    have auth : instrument x.federal = .publicLaw118_148 := by simp [instrument,yr]
    have ca (s : Nat) :
        (((∃ r, Requirements false r x.california) → s = x.california.amount) ∧
        ((∀ r, ¬Requirements false r x.california) → s = 0)) ↔ s = excludedCA false x.california := by
      by_cases a : ∃ r, Requirements false r x.california
      · obtain ⟨r,yes⟩ := a
        rw [no_stacking false r x.california yes]
        grind
      · have none : ∀ r, ¬Requirements false r x.california := by simpa using a
        rw [none_claimed _ _ none]
        grind
    simp only [paymentLaw, valid, yr, cy, amount, rec, true_and, not_true_eq_false,
      false_and, false_or, ← changing_authority, wildfireExclusion, ite_true, auth, Option.some.injEq]
    simp [comparePayment, yr, cy, amount, rec, auth]
    constructor
    · rintro rfl
      refine ⟨_, rfl, rfl, ⟨rfl, rfl⟩, rfl, ?_, ?_, ?_⟩
      · exact fun r ok => ((ca _).2 rfl).1 ⟨r,ok⟩
      · exact ((ca _).2 rfl).2
      · simp
    · rintro ⟨⟨a,b,c,d,e⟩, rfl, src, pay, list, yes, no, add⟩
      have := (ca d).1 ⟨fun ⟨r,h⟩ => yes r h,no⟩
      grind
  · have guard : (x.federal.taxYear != 2025 || x.california.taxYear != 2025 ||
        x.california.amount != x.federal.gross || !recorded x.federal) = true := by
      simp [valid] at h
      simp
      grind
    simp only [comparePayment, guard, ite_true, paymentLaw, h, not_false_eq_true, true_and,
      false_and, or_false, eq_comm]

def campPayment : Settlement :=
  let payment := {forestFire 2025 with
    declaration165iForestOrRangeFire := some ⟨2018,11,12⟩
    otherwiseCompensatedPortion := 2000}
  ⟨payment, incidentFacts .trust⟩

theorem camp_adjustment : comparePayment campPayment =
    .ordinary ⟨.publicLaw118_148,28000,[.trust,.general],30000,-2000⟩ := by decide +kernel

def twoReturns := rule paymentLaw comparePayment separate_sources campPayment

/-- SB 946 (2024) tests the beneficiary of the payment and that person's
    expenses or obligations separately from the taxpayer's ownership. -/
structure ResidentialCosts where
  benefitsResidentialOwner : Bool
  benefitsResidentialOccupant : Bool
  beneficiaryPaidForMitigation : Bool
  beneficiaryIncurredObligation : Bool
  deriving Repr, ToJson, FromJson

inductive Question where
  | payment (claim : Claim)
  | records (request : ProofRequest)
  | reporting (measure : PublicMeasure)
  | hardening (project : Hardening)
  | grant (project : Hardening) (costs : ResidentialCosts)
  | confidentiality (sharing : SharedFireData)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | eligibility (effect : Eligibility)
  | requestsMet (yes : Bool)
  | reportCompliant (yes : Bool)
  | excluded (dollars : Nat)
  | differentYears (underFTB2025 : Nat) (underExpandedDefinition : Nat)
  | mitigationTermUnresolved (underFTB2025 : Nat)
  | data (mayProvide : Bool) (recipientBoundBy19542 : Bool)
  deriving Repr, DecidableEq, ToJson

def offices (company : Bool) (route : Option Route) : List FireOffice :=
  if company then [] else match route with
  | none => [.jointPowers, .emergencyServices]
  | some .kincade => [.analystKincade]
  | some .zogg => [.analystZogg]
  | _ => []

private def uncertain : Outcome Answer :=
  .needs "RTC §24309.1(b)(3) refers only to (b)(2)(A) and (B). Review the records duty for Woolsey."

def recordsLaw (co : Bool) (r : Route) (p : ProofRequest) (v : Bool) : Prop :=
  Requirements co r p.payment ∧ ¬(co ∧ r=.edison ∧ p.payment.incident=.woolsey2018) ∧
  (v=true ↔ (p.ftbSeeksEntityRecords → (if r=.trust then p.annualListNamesAddressesDatesAmounts
    else p.furnishedAsFTBRequests)) ∧ (r=.general →
    (p.taxpayerSeeksEntityRecords → p.furnishedAsTaxpayerRequests) ∧
    (p.taxpayerAskedForNecessaryInfo → p.taxpayerProvidedAllPrescribedInformation)))

/-- Literal SB 195 definition. Its application to an earlier payment is
    distinct from the operative date of the amendment in FTB's analysis. -/
def hardeningLaw (p : Hardening) (n : Nat) : Prop :=
  if p.ownsTarget ∧ p.activity ≠ .unrelated ∧
    (p.activity=.wildfireLossMitigation → p.reducesRiskToResidentialStructureOrContents) ∧
    (p.authority=.mitigation8654_2 ∨ p.authority=.publicResources91510) ∧
    2024≤p.taxYear ∧ p.taxYear≤2030
  then n=p.eligibleActivityFinancialAssistanceReceived else n=0

def disputedMitigation (p : Hardening) :=
  p.ownsTarget && p.activity == .wildfireLossMitigation &&
    !p.reducesRiskToResidentialStructureOrContents &&
    (p.authority == .mitigation8654_2 || p.authority == .publicResources91510)

def amountUnder946 (p : Hardening) (costs : Option ResidentialCosts) : Option Nat :=
  if p.taxYear < 2024 || 2029 ≤ p.taxYear || p.authority != .mitigation8654_2 ||
      !p.ownsTarget || !p.reducesRiskToResidentialStructureOrContents ||
      p.eligibleActivityFinancialAssistanceReceived == 0 then some 0
  else costs.map fun c =>
    if (c.benefitsResidentialOwner || c.benefitsResidentialOccupant) &&
        (c.beneficiaryPaidForMitigation || c.beneficiaryIncurredObligation)
    then p.eligibleActivityFinancialAssistanceReceived else 0

def priorPayment (p : Hardening) (costs : Option ResidentialCosts) (n : Nat) : Prop :=
  if 2024 ≤ p.taxYear ∧ p.taxYear < 2029 ∧ p.authority = .mitigation8654_2 ∧
      p.ownsTarget ∧ p.reducesRiskToResidentialStructureOrContents ∧
      p.eligibleActivityFinancialAssistanceReceived > 0 then
    ∃ c, costs = some c ∧
      (if (c.benefitsResidentialOwner ∨ c.benefitsResidentialOccupant) ∧
          (c.beneficiaryPaidForMitigation ∨ c.beneficiaryIncurredObligation)
       then n = p.eligibleActivityFinancialAssistanceReceived else n = 0)
  else n = 0

theorem old_payment_agrees (p : Hardening) (costs : Option ResidentialCosts) (n : Nat) :
    amountUnder946 p costs = some n ↔ priorPayment p costs n := by
  cases costs <;> simp [amountUnder946, priorPayment] <;> grind

private def missingCosts : Outcome Answer :=
  .needs "Use grant to identify the residential beneficiary and mitigation costs under SB 946."

def compareDefinitions (p : Hardening) (prior expanded : Nat) : Outcome Answer :=
  if disputedMitigation p && p.eligibleActivityFinancialAssistanceReceived > 0 then
    .special (.mitigationTermUnresolved prior)
  else if prior = expanded then .ordinary (.excluded prior)
  else .special (.differentYears prior expanded)

def grant2025 (p : Hardening) (costs : Option ResidentialCosts) : Outcome Answer :=
  inYear p.taxYear (liftAnswer (amountUnder946 p costs)
    (fun n => compareDefinitions p n (hardenStructure p)) missingCosts)

def grantLaw (p : Hardening) (costs : Option ResidentialCosts) (y : Outcome Answer) : Prop :=
  thisYear p.taxYear (fun v => ∃ n, hardeningLaw p n ∧
    liftLaw (priorPayment p costs) (fun earlier => compareDefinitions p earlier n) missingCosts v) y

theorem grant_agrees (p : Hardening) (costs : Option ResidentialCosts) (y : Outcome Answer) :
    grant2025 p costs = y ↔ grantLaw p costs y := by
  unfold grant2025 grantLaw
  apply year_agrees
  have eq (n) : hardeningLaw p n ↔ hardenStructure p = n :=
    (owner_in_program p n).symm.trans (by simp)
  simp only [eq, exists_eq_left']
  exact lift_agrees _ _ _ _ _ (old_payment_agrees p costs)

def decideClaim (co : Bool) (r : Option Route) (q : Question) : Outcome Answer :=
  match q, r with
  | .payment p, some route =>
    inYear p.taxYear (liftAnswer (letter co route p) (fun a => .ordinary (.eligibility a)) .outside)
  | .records p, some route =>
    inYear p.payment.taxYear (liftAnswer (requestsMet co route p) (fun b => .ordinary (.requestsMet b))
      (if qualifies co route p.payment then uncertain else .outside))
  | .reporting p, _ =>
    liftAnswer (published (offices co r) p) (fun b => .ordinary (.reportCompliant b))
      (if p.deliveryDate.valid then .outside else .needs "Check the delivery date.")
  | .hardening p, none => grant2025 p none
  | .grant p c, none => grant2025 p (some c)
  | .confidentiality p, none =>
    let (allowed, secret) := shareWithAuthority p
    if co then .outside else .ordinary (.data allowed secret)
  | _, _ => .outside

def claimLaw (co : Bool) (r : Option Route) (q : Question) (y : Outcome Answer) : Prop :=
  match q, r with
  | .payment p, some route =>
    thisYear p.taxYear (liftLaw (Entitled co route p) (fun a => .ordinary (.eligibility a)) .outside) y
  | .records p, some route =>
    thisYear p.payment.taxYear (liftLaw (recordsLaw co route p)
      (fun b => .ordinary (.requestsMet b)) (if qualifies co route p.payment then uncertain else .outside)) y
  | .reporting p, _ =>
    liftLaw (fun b => p.officeAndProgram ∈ offices co r ∧ p.deliveryDate.valid ∧
        (b = true ↔ TimelyMeasure p)) (fun b => .ordinary (.reportCompliant b))
      (if p.deliveryDate.valid then .outside else .needs "Check the delivery date.") y
  | .hardening p, none => grantLaw p none y
  | .grant p c, none => grantLaw p (some c) y
  | .confidentiality p, none =>
    if co then y = .outside else ∃ a b, y = .ordinary (.data a b) ∧
      (a=true ↔ p.requestedByJointPowersAuthority ∧ p.availableExcludedAmountDataWithin17138_8c) ∧
      (b=true ↔ p.taxpayerDataActuallyReceivedUnderThisSection)
  | _, _ => y = .outside

theorem claim_agrees (co : Bool) (r : Option Route) (q : Question) (y : Outcome Answer) :
    decideClaim co r q = y ↔ claimLaw co r q y := by
  cases q <;> cases r <;> simp only [decideClaim, claimLaw]
  case payment.some p a => exact year_agrees _ _ _ _ (lift_agrees _ _ _ _ _ (applicable_letter co a p))
  case records.some p a => exact year_agrees _ _ _ _ (lift_agrees _ _ _ _ _ (responses_due co a p))
  case reporting.none p => exact lift_agrees _ _ _ _ _ (each_report _ p)
  case reporting.some p a => exact lift_agrees _ _ _ _ _ (each_report _ p)
  case hardening.none p => exact grant_agrees p none y
  case grant.none p c => exact grant_agrees p (some c) y
  case confidentiality.none p =>
    cases co
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro rfl
        exact ⟨_, _, rfl, (preserves19542 p _).1 rfl⟩
      · rintro ⟨a,b,rfl,h⟩
        have ee := Option.some.inj ((preserves19542 p (a,b)).2 h)
        rw [ee]
    · simp [eq_comm]
  all_goals exact eq_comm

def california (co : Bool) (r : Option Route) : Rule :=
  let sample := match r with
    | some a => Question.payment (incidentFacts a)
    | none => .grant ⟨.fuelModification,2025,.publicResources91510,true,true,2500⟩
        ⟨false,true,false,true⟩
  rule (claimLaw co r) (decideClaim co r) (claim_agrees co r) sample

theorem disputed_property :
    let x : Hardening := ⟨.wildfireLossMitigation,2025,.publicResources91510,true,false,2500⟩
    decideClaim false none (.hardening x) = .special (.mitigationTermUnresolved 0) ∧
    decideClaim false none (.hardening {x with activity := .fuelModification}) =
      .special (.differentYears 0 2500) := by decide +kernel

theorem grant_across_amendment (company : Bool) :
    let p : Hardening := ⟨.structureHardening,2025,.mitigation8654_2,true,true,2500⟩
    let resident : ResidentialCosts := ⟨false,true,false,true⟩
    let newProgram := {p with authority := .publicResources91510}
    decideClaim company none (.hardening p) = missingCosts ∧
    decideClaim company none (.grant p resident) = .ordinary (.excluded 2500) ∧
    decideClaim company none (.grant p {resident with beneficiaryIncurredObligation := false}) =
      .special (.differentYears 0 2500) ∧
    decideClaim company none (.grant newProgram resident) = .special (.differentYears 0 2500) ∧
    hardenStructure {newProgram with taxYear := 2026} = 2500 ∧
    hardenStructure {newProgram with taxYear := 2031} = 0 := by
  cases company <;> decide +kernel

end TaxLaw.CheckWildfire
