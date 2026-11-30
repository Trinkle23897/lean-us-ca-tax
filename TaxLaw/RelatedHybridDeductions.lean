import TaxLaw.HybridPaymentSources

namespace TaxLaw.CorporateEarningsLaw
open Lean

def permittedMismatchRoute (payer : SpecifiedPayer) (x : HybridPayment) : Bool :=
  match x.relation with
  | .ignored assigned => assigned ≤ ignored267A x && x.kind != .outside
  | .deemedBranch _ => payer == .taxableBranch
  | .imputedUSOnly | .repo _ => x.kind == .interest || x.kind == .structuredInterest
  | _ => true
def valid267APayment (payer : SpecifiedPayer) (x : HybridPayment) :=
  let i := x.inclusion
  let us := x.reductions
  let basisRecovery := match x.relation with
    | .instrument true _ => x.kind == CoveredExpense.interest
    | _ => false
  x.amount > 0 && controlFacts954 x.party.connection && permittedMismatchRoute payer x &&
    (basisRecovery || x.qualifyingPrincipalOffset == 0) &&
    i.offset ≤ i.counted && max i.counted i.withMatchingTreatment ≤ x.amount &&
    i.normalRateBP > 0 && i.expectedYearEnd.all California.Date.valid &&
    us.residentOrBranch+us.section951+us.section1293+us.testedSubjectTo250+us.testedFull ≤ x.amount &&
    (i.imposesTax || i.withMatchingTreatment == 0) &&
    x.imported.all (fun c => controlFacts954 c.incurredBy.connection &&
      c.afterSuperiorClaims ≤ c.availableDeduction)
structure RelatedDenial where
  related : Relationship954
  payer : SpecifiedPayer
  -- Candidate amount otherwise denied, in exact dollars.
  numerator : Nat
  denominator : Nat
  deriving Repr, FromJson, ToJson
structure HybridYear where
  period : EnterpriseLaw.MeasuringYear
  payer : SpecifiedPayer
  payments : List HybridPayment
  relatedPayments : List RelatedDenial := []
  dualIncomeIncludingQualifyingDividends : Nat := 0
  dualDeductionsExceptDisregarded : Nat := 0
  -- Includes accounting-period allocation under Reg. §1.267A-4,
  -- all specified recipients, no reused offsets or currency losses.
  relationshipsInclusionsAndAllocationsVerified : Bool
  stateTreatmentReconciled : Bool := false
  deriving Repr, FromJson, ToJson
def validHybridYear (s : HybridYear) :=
  let ids := s.payments.map (·.id)
  let ignored := (s.payments.map ignored267A).sum
  let dual := s.dualIncomeIncludingQualifyingDividends-s.dualDeductionsExceptDisregarded
  s.relationshipsInclusionsAndAllocationsVerified && EnterpriseLaw.annualPeriod s.period &&
    s.period.begins.year == 2025 && (ISO.afterMonths s.period.ends 36).valid &&
    validPayer267A s.payer && ids.eraseDups.length == ids.length && s.payments.all (valid267APayment s.payer) &&
    (s.payments.map dualAssigned).sum == min ignored dual &&
    s.relatedPayments.all (fun a => a.denominator > 0 && validPayer267A a.payer && controlFacts954 a.related)
def related267AAmount (x : RelatedDenial) : Rat :=
  if related954 x.related && payer267A x.payer then (x.numerator:Rat)/x.denominator else 0
def priorToMinimum267A (s : HybridYear) (x : HybridPayment) : Rat :=
  if payer267A s.payer then (tentative267A s.period.ends x).denied else 0
def relevant267A (s : HybridYear) : Rat :=
  (s.payments.map (priorToMinimum267A s)).sum+(s.relatedPayments.map related267AAmount).sum
def denial267A (s : HybridYear) (x : HybridPayment) : Rat :=
  if relevant267A s < 50000 then 0 else priorToMinimum267A s x
def includingCurrency267A (s : HybridYear) (x : HybridPayment) : Rat :=
  let n := denial267A s x
  max 0 (n-(x.currencyGain988:Rat)*n/x.amount)
def borrowing267A (x : HybridPayment) := x.kind == .interest || x.kind == .structuredInterest
def annualHybridDenial (s : HybridYear) (interest : Bool) :=
  let ps := s.payments.filter (fun x => if interest then borrowing267A x else x.kind == .royalty)
  (ps.map (includingCurrency267A s)).sum
theorem below_group_minimum (s : HybridYear) (x : HybridPayment) (small : relevant267A s < 50000) :
    denial267A s x = 0 := by simp [denial267A,small]

def foreignCreditor : MismatchParty :=
  {connection := .controlsOrControlled ⟨51,100,51,100⟩}
def foreignRebate : HybridPayment :=
  {id := 1,kind := .interest,amount := 75000,party := foreignCreditor,relation := .instrument true false,
   inclusion := {counted := 75000,offset := 48000,withMatchingTreatment := 75000,participationRelief := true}}
def groupRebate (another : Nat) : HybridYear :=
  {period := EnterpriseLaw.calendar25,payer := .domestic,payments := [foreignRebate],
   relatedPayments := [⟨foreignCreditor.connection,.domestic,another,1⟩],
   relationshipsInclusionsAndAllocationsVerified := true,stateTreatmentReconciled := true}
theorem group_floor_and_strict_ownership :
    annualHybridDenial (groupRebate 1999) true = 0 ∧
    annualHybridDenial (groupRebate 2000) true = 48000 ∧
    annualHybridDenial {groupRebate 2000 with
      relatedPayments := [⟨.controlsOrControlled ⟨50,100,50,100⟩,.domestic,2000,1⟩]} true = 0 :=
  by decide +kernel
def particularPreference (bp : Nat) : ForeignInclusion :=
  {counted := 50000,withMatchingTreatment := 50000,normalRateBP := 2000,specificRateBP := bp}
theorem foreign_preferences_and_deferral :
    let measure := fun t => foreignInclusion267A EnterpriseLaw.calendar25.ends 50000 t
    measure (particularPreference 1800) = 50000 ∧ measure (particularPreference 400) = 10000 ∧
    measure (particularPreference 200) = 0 ∧
    measure {particularPreference 2000 with expectedYearEnd := some ⟨2028,12,31⟩} = 50000 ∧
    measure {particularPreference 2000 with expectedYearEnd := some ⟨2029,1,1⟩} = 0 :=
  by decide +kernel
def importedClaim (knew : Bool) : HybridPayment :=
  let p : MismatchParty := ⟨.none,true,knew,true⟩
  let n : ImportedOffset :=
    {incurredBy := foreignCreditor,availableDeduction := 130000,afterSuperiorClaims := 110000,
     linksNetOfOtherPayments := [100000,90000],everyIntermediaryConnected := true,equalPriorityOtherClaims := 75000}
  {foreignRebate with
    party := p,relation := .other,imported := some n,inclusion := {counted := 75000,withMatchingTreatment := 75000}}
theorem competing_imported_claims_and_inclusions :
    let measure := fun p => (tentative267A EnterpriseLaw.calendar25.ends p).denied
    measure (importedClaim true) = 55000 ∧ measure (importedClaim false) = 0 ∧
    measure {foreignRebate with reductions := {section951 := 30000}} = 18000 ∧
    measure {foreignRebate with reductions := {testedSubjectTo250 := 30000}} = 33000 :=
  by decide +kernel
theorem royalty_sale_and_principal_recovery :
    let royalty := {foreignRebate with kind := .royalty,relation := .instrument true true}
    let paid := {foreignRebate with inclusion := {counted := 0,withMatchingTreatment := 75000},
                                    qualifyingPrincipalOffset := 5000}
    (tentative267A EnterpriseLaw.calendar25.ends royalty).denied = 0 ∧
    (tentative267A EnterpriseLaw.calendar25.ends paid).denied = 70000 ∧
    annualHybridDenial {groupRebate 2000 with payments := [{foreignRebate with currencyGain988 := -750}]} true = 48480 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
