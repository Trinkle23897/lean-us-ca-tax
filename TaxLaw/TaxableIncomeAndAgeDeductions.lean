import TaxLaw.GrossIncomeByOwner
import TaxLaw.AdjustedExpense

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TaxCode.Individual (Filing)
open Definitions (Deduction DeductionFacts Change Vision)

structure DeductionYear where
  began : Nat
  details : DeductionFacts
  agi : Int
  above : Nat := 0
  validItemsAfterLimits : Nat := 0
  requestedItemization : Bool := false
  originalItemizes : Bool := false
  election : Change := ⟨true,false,true,false,true,true,false⟩
  allowed199A : Nat := 0
  qualifiedCash170p : Nat := 0
  qualifiedTips : Nat := 0
  qualifiedOvertime : Nat := 0
  qualifiedAutoInterest : Nat := 0
  excessDisasterLossNotIncludedElsewhere : Nat := 0
  dependentsWithTin : Nat := 0
  headTin : Bool := true
  spouseTin : Bool := true
  evidenceForHeadVision : Option Vision := none
  spouseDiedThisYear : Bool := false
  verifiedAtDeathOrClose : Bool := true
  historicalExemption : Nat := 0
  periodThreshold68 : Nat := 0
  deriving Repr, ToJson, FromJson

def rateYear63 (q : DeductionYear) :=
  q.verifiedAtDeathOrClose && (q.began==2025 || q.began==2026) &&
    q.evidenceForHeadVision.all (fun v =>
      v.denominator>0 && Definitions.blind v == q.details.household.head.blind)

def elected63 (q : DeductionYear) :=
  if Definitions.availableElection q.election then q.requestedItemization else
    q.election.postFilingChange && q.originalItemizes

def standardLimit63 (q : DeductionYear) : Nat :=
  let f := q.details.household.filing
  if q.began==2025 then (TaxCode.Individual.B.basicStandard f).toNat else
    match f with
    | .mfj | .qss => 32200 | .hoh => 24150 | _ => 16100

def dependent63 (d : DeductionFacts) :=
  d.household.canBeClaimedAsDependent || d.spouseDependent

def perBox63 (q : DeductionYear) : Nat :=
  let f := q.details.household.filing
  (TaxCode.Individual.B.additionalUnit f).toNat + if q.began==2026 then 50 else 0

def deniedStandard (q : DeductionYear) :=
  Definitions.barred q.details (q.details.federal.spouseItemizes || elected63 q)

def basic63 (q : DeductionYear) :=
  let d := q.details
  if deniedStandard q then 0 else
    if dependent63 d then min (standardLimit63 q) (Standard.dependentAmount d.household d.otherEarned).toNat
    else standardLimit63 q

def additional63 (q : DeductionYear) :=
  if deniedStandard q then 0 else
    (TaxCode.Individual.B.additionalCount q.details.household q.details.federal).toNat * perBox63 q

def seniorMAGI (q : DeductionYear) := q.agi + q.details.federal.excludedIncome

def eligibleSeniorFacts (q : DeductionYear) :=
  let f := q.details.federal
  {f with headSsn := f.headSsn && q.headTin, spouseSsn := f.spouseSsn && q.spouseTin}

def eligiblePeriod151 (q : DeductionYear) :=
  q.began≥2025 && q.began<2029 && !q.details.estateTrustCommonTrustFundOrPartnership

def seniorAmount151 (q : DeductionYear) :=
  if eligiblePeriod151 q then
    (TaxCode.Individual.B.seniorDeduction q.details.household (seniorMAGI q) (eligibleSeniorFacts q)).toNat
  else 0

def cashWithoutItemization (q : DeductionYear) :=
  if q.began==2026 && !elected63 q && !q.details.estateTrustCommonTrustFundOrPartnership then
    min q.qualifiedCash170p (if q.details.household.filing == .mfj then 2000 else 1000)
  else 0

def separatelyAllowed63 (q : DeductionYear) :=
  seniorAmount151 q + q.allowed199A + cashWithoutItemization q + q.qualifiedTips +
    q.qualifiedOvertime + q.qualifiedAutoInterest + q.excessDisasterLossNotIncludedElsewhere

def netTaxBase63 (q : DeductionYear) : Int :=
  let useItem := elected63 q || q.details.estateTrustCommonTrustFundOrPartnership
  let first := if useItem then q.validItemsAfterLimits else basic63 q + additional63 q
  q.agi - first - separatelyAllowed63 q

def incomeBase63 (q : DeductionYear) : List EstimateLine :=
  let d := q.details
  let ok := rateYear63 q
  let individual := !d.estateTrustCommonTrustFundOrPartnership
  let no := ok && individual && !elected63 q
  let non := baseLine no
  let general := ok && !no
  let f := d.household.filing
  let basic := basic63 q
  let extra := additional63 q
  let unit := perBox63 q
  let full := standardLimit63 q
  let both := f == .mfj || f == .qss
  let status := fun active => baseLine (ok && active) full
  let dep := ok && dependent63 d
  let nil := fun b => baseLine (ok && b) 0
  [signedLine general (netTaxBase63 q) ++ missingEstimate (!ok) "Verify 2025 or 2026 and age and blindness at close or death.",
   signedLine no (netTaxBase63 q),non (basic+extra),non (seniorAmount151 q),non q.allowed199A,
   baseLine (no && q.began>2025) (cashWithoutItemization q),non q.qualifiedTips,non q.qualifiedOvertime,
   non q.qualifiedAutoInterest,non q.excessDisasterLossNotIncludedElsewhere,
   baseLine ok (basic+extra),baseLine ok (basic+extra),baseLine ok basic,baseLine ok extra,
   status true,status both,status (f == .mfj),status (f == .qss),status (f == .hoh),status (!both && f != .hoh),
   baseLine ok extra,baseLine ok unit,baseLine ok (if f == .single || f == .hoh then 750 else 600),
   taxLine ok "Use §1(f)(3) only for applicable unreplaced amounts.",numbers ok 1987,numbers ok 1997,
   baseLine dep basic,baseLine dep 1350,
   signedLine dep (d.household.wages + d.household.seIncome - TaxCode.Individual.A.halfSeTax d.household+d.otherEarned+450),
   nil (deniedStandard q),nil (f == .mfs && (d.federal.spouseItemizes || elected63 q)),nil d.nonresidentAlien,
   nil d.shortAccountingChange443a1,nil (!individual),nil (deniedStandard q),
   status true,status true,baseLine (ok && f == .hoh) 23625,baseLine (ok && f != .hoh) 15750,
   taxLine ok "Do not index basic amounts again under (c)(4).",status (q.began>2025),
   baseLine (ok && q.began>2025) (if f == .hoh then 23625 else 15750),
   numbers (ok && q.began>2025) 2024,baseLine (ok && q.began>2025) 50]

def lateElectionsAndSight (q : DeductionYear) : List EstimateLine :=
  let d := q.details
  let ok := rateYear63 q
  let h := d.household
  let spouse := h.filing == .mfj || (h.filing == .mfs && d.federal.spouseNoIncomeNotDependent)
  let aged := h.head.age≥65
  let old := spouse && h.spouse.any (fun s => s.age≥65)
  let blind := spouse && h.spouse.any (·.blind)
  let box := fun b => baseLine (ok && !deniedStandard q && b) (perBox63 q)
  let e := q.election
  let changes := e.postFilingChange && e.spouseSeparateCorrespondingYear
  [baseLine ok q.validItemsAfterLimits,baseLine ok q.above,baseLine ok (separatelyAllowed63 q),
   baseLine (ok && elected63 q) q.validItemsAfterLimits,
   taxLine (e.electionOnReturnAsPrescribed && q.requestedItemization) "Itemize on return.",
   taxLine (e.postFilingChange && Definitions.availableElection e) "Accept amended election.",
   taxLine (changes && e.consistentSpouseChange) "Consistent spouse election.",
   taxLine (changes && e.bothConsentedInWritingToAttributableAssessmentDespiteLimitations)
      "Apply written deficiency consent.",
   taxLine (e.postFilingChange && e.correspondingSpouseTaxCompromised7122) "Disallow this change.",
   box (aged || old),box aged,box old,box (h.head.blind || blind),box h.head.blind,box blind,
   taxLine q.spouseDiedThisYear "Measure the spouse's sight at death.",
   box (h.filing == .single || h.filing == .hoh),
   taxLine (ok && h.head.blind) "Acuity no better than 20/200 or visual field no wider than 20 degrees.",
   taxLine true "Use §7703 marital status."]

def taxableRows63 (q : DeductionYear) := incomeBase63 q ++ lateElectionsAndSight q

def phasedHistorical151 (q : DeductionYear) :=
  let increment := if q.details.household.filing == .mfs then 1250 else 2500
  min 100 (2*((q.agi.toNat-q.periodThreshold68+increment-1)/increment))

def exemptionRows151 (q : DeductionYear) : List EstimateLine :=
  let d := q.details
  let h := d.household
  let on := q.verifiedAtDeathOrClose && !d.estateTrustCommonTrustFundOrPartnership
  let after := q.began>2017
  let old := on && !after
  let period := on && eligiblePeriod151 q
  let f := eligibleSeniorFacts q
  let joint := h.filing == .mfj
  let eligible := period && h.filing != .mfs
  let num := (TaxCode.Individual.B.seniorCount h f).toNat
  let per := (TaxCode.Individual.B.seniorPerPerson h.filing (seniorMAGI q)).toNat
  let normal := if after then 0 else q.historicalExemption * (100-phasedHistorical151 q)/100
  let one := fun b => baseLine (on && b) normal
  let entitledSpouse := joint || (h.filing == .mfs && f.spouseNoIncomeNotDependent)
  let count := (if q.headTin && !h.canBeClaimedAsDependent then 1 else 0) +
    (if entitledSpouse && q.spouseTin && !d.spouseDependent then 1 else 0) + q.dependentsWithTin
  [baseLine on (normal*count+seniorAmount151 q),
   one (q.headTin && !h.canBeClaimedAsDependent) ++ one (q.spouseTin && entitledSpouse && !d.spouseDependent),
   baseLine on (q.dependentsWithTin*normal),one true,baseLine old 2000,
   baseLine (on && h.canBeClaimedAsDependent) 0,one (!after),[clause old False (.rate (phasedHistorical151 q) 100)],
   taxLine on "Determine claimability independently of an income phaseout.",
   baseLine (old && q.began>1989) q.historicalExemption,baseLine old 2000,numbers old 1988,
   one after,one after,taxLine (on && after) "Preserve entitlement for other sections despite the zero exemption.",
   baseLine period (seniorAmount151 q),numbers period num,
   baseLine (eligible && h.head.age≥65 && f.headSsn) per,
   baseLine (eligible && joint && h.spouse.any (fun s => s.age≥65) && f.spouseSsn) per,
   baseLine eligible (6000-per),signedLine period (seniorMAGI q),
   numbers period num,taxLine period "Apply §24(h)(7) to each claimant's SSN.",
   baseLine (period && h.filing == .mfs) 0,numbers on count]

def crossReferences153 (q : DeductionYear) : List EstimateLine :=
  [taxLine q.details.estateTrustCommonTrustFundOrPartnership "For estates and trusts use §642(b).",
   taxLine q.details.nonresidentAlien "Apply §873(b)(3).",taxLine true "Apply §7703."]

def ageAndGiving (y : Nat) : DeductionYear :=
  let d := ParentLaw.standardInput .mfj
  let h := {d.household with head := {age := 67},spouse := some {age := 65}}
  {began := y, details := {d with household := h},agi := 200000,qualifiedCash170p := 2500}

theorem giving_and_two_seniors :
    let old := ageAndGiving 2025
    let current := ageAndGiving 2026
    (seniorAmount151 old,seniorAmount151 current,netTaxBase63 old,netTaxBase63 current) =
      (6000,6000,159300,156500) ∧ seniorAmount151 (ageAndGiving 2029)=0 := by decide +kernel

theorem standard_and_blind63 (q : DeductionYear) :
    [(incomeBase63 q).length,(lateElectionsAndSight q).length,(exemptionRows151 q).length] =
      [44,19,25] := by rfl

end TaxLaw.IncomeDeductionsLaw
