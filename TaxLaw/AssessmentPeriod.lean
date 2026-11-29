import TaxLaw.RefundBoth
namespace TaxLaw.Remedy
open SourceReading Procedure Merchants Lean
structure Missing where
  grossShownBeforeBusinessCosts : Nat
  otherIncludibleOmitted : Nat
  adequatelyDisclosedOther : Nat
  grossUnderstatedForBasis : Nat
  countableForeignAssetPart : Nat
  other951aOmission : Bool
  deriving Repr,ToJson,FromJson
def omission (m : Missing) := m.otherIncludibleOmitted - m.adequatelyDisclosedOther + m.grossUnderstatedForBasis
def years (us : Bool) (m : Missing) :=
  if 4*omission m > m.grossShownBeforeBusinessCosts || (us && (m.countableForeignAssetPart > 5000 || m.other951aOmission)) then 6
  else if us then 3 else 4
theorem omission_boundary (m : Missing) (quarter : 4*omission m = m.grossShownBeforeBusinessCosts)
    (maxForeign : m.countableForeignAssetPart ≤ 5000) (noCfc : m.other951aOmission = false) :
    years true m = 3 ∧ years false m = 4 := by simp [years,quarter,Nat.not_lt.mpr maxForeign,noCfc]
theorem basis_counts (m : Missing) : m.grossUnderstatedForBasis ≤ omission m := by unfold omission; omega
inductive ForeignReport where
  | noFailure
  | incomplete (eventuallyFurnished : Option Date) (reasonableCauseWithoutWillfulness relatedIssue : Bool)
  deriving Repr,ToJson,FromJson
structure Examination where
  due : Date
  actual : Option Date
  fraudWithIntent : Bool
  omission : Missing
  federalForeign : ForeignReport
  validWrittenGeneralAgreementThrough : Option Date
  extraSignedAdmissionCovered : Option Date
  deriving Repr,ToJson,FromJson
inductive Expiry where
  | noGeneralLimit
  | awaitsInformation
  | finite (nominal : Date)
  deriving Repr,DecidableEq,ToJson
def foreignEnd (original : Date) : ForeignReport → Expiry
  | .noFailure => .finite original
  | .incomplete reported reasonable related =>
    if reasonable && !related then .finite original else
    match reported with
    | none => .awaitsInformation
    | some day => .finite (laterDate original (months day 36))
theorem reasonable_scope (d : Date) (r : Option Date) :
    foreignEnd d (.incomplete r true false) = .finite d := rfl
def withConsent (d : Date) (date : Option Date) := laterDate d (date.getD d)
def initialEnd (us : Bool) (r : Examination) (usConsent : Option Date) : Expiry :=
  match r.actual with
  | none => .noGeneralLimit
  | some d =>
    if r.fraudWithIntent then .noGeneralLimit else
    let ordinary := months (laterDate d r.due) (12*years us r.omission)
    let consent := withConsent ordinary r.validWrittenGeneralAgreementThrough
    if us then foreignEnd consent r.federalForeign
    else .finite (withConsent consent (usConsent.map (fun e => months e 6)))
def lastAdmission (day : Date) (received : Date) :=
  received.stamp ≤ day.stamp && civilDay day - civilDay received < 60
def additional (before : Expiry) (received : Option Date) : Expiry :=
  match before,received with
  | .finite d, some v => if lastAdmission d v then .finite (laterDate d (California.Statute.plusDays 60 v)) else before
  | _,_ => before
structure Available where
  omittedAmount : Nat
  nominalYearsWithoutOtherExceptions : Nat
  period : Expiry
  additionalAmountOnly : Expiry
  deriving Repr,DecidableEq,ToJson
def canAssess (us : Bool) (x : Examination) (usConsent : Option Date) : Available :=
  let k := initialEnd us x usConsent
  ⟨omission x.omission,years us x.omission,k,additional k x.extraSignedAdmissionCovered⟩
def assessment : Article "US:6501" := ⟨onFacts (fun x => canAssess true x none)⟩
theorem no_general_expiry (q : Examination) (u : Bool) (signed : Option Date) (h : q.actual = none) :
    (canAssess u q signed).period = .noGeneralLimit := by simp [canAssess,initialEnd,h]
structure ExaminationPair where
  irs : Examination
  ftb : Examination
  bothOrdinary2025IndividualWithoutSuspensionOrOtherOverride : Bool
  deriving Repr,ToJson,FromJson
structure BothWindows where
  federalAssessment : Available
  californiaMailingOfNotice : Available
  deriving Repr,ToJson,DecidableEq
def right (x : Examination) :=
  let extra := match x.federalForeign with | .noFailure => [] | .incomplete d .. => d.toList
  x.due == date25 && x.omission.adequatelyDisclosedOther ≤ x.omission.otherIncludibleOmitted &&
  x.omission.countableForeignAssetPart ≤ omission x.omission &&
    (extra ++ x.actual.toList ++ x.validWrittenGeneralAgreementThrough.toList ++ x.extraSignedAdmissionCovered.toList).all
       (fun d => d.valid && d.year ≥ 2026)
def compareExams (x : ExaminationPair) : Except String BothWindows := do
  if !x.bothOrdinary2025IndividualWithoutSuspensionOrOtherOverride || !right x.irs || !right x.ftb ||
     (x.ftb.extraSignedAdmissionCovered.isSome && (years false x.ftb.omission != 4 ||
       x.ftb.validWrittenGeneralAgreementThrough.isSome || x.irs.validWrittenGeneralAgreementThrough.isSome)) then
    throw "Review filing, disclosure, agreement validity, signed admission scope, holiday and suspensions including federal change reports."
  return ⟨canAssess true x.irs none,canAssess false x.ftb x.irs.validWrittenGeneralAgreementThrough⟩
def quarterOmitted (extraBasis foreign : Nat) (extended : Bool) : ExaminationPair :=
  let o : Missing := ⟨100000,34000,9000,extraBasis,foreign,false⟩
  { irs := ⟨date25,some ⟨2026,6,18⟩,false,o,.noFailure,if extended then some ⟨2031,8,28⟩ else none,none⟩
    ftb := ⟨date25,some ⟨2026,6,18⟩,false,o,.noFailure,none,none⟩
    bothOrdinary2025IndividualWithoutSuspensionOrOtherOverride := true }
end TaxLaw.Remedy
