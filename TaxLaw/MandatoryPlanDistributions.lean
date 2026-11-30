import TaxLaw.RequiredDraws
import TaxLaw.QualificationThroughCoverage

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

structure PlanRecipient where
  designated : Bool := false
  born : Date := ⟨2000,1,1⟩
  spouse : Bool := false
  employeeChild : Bool := false
  disabled72 : Bool := false
  chronicWithRequiredCertification : Bool := false
  revertsToSpouse : Bool := false
  appliesLifeException : Bool := true
  spouseEmployeeElection : Bool := false
  edbDeathAfterLifeStart : Option Date := none
  trustBeneficiaries : Nat := 0
  trustAllDesignatedIncludingPermittedCharities : Bool := false
  trustHasDisabledOrIllEDB : Bool := false
  trustImmediatelyDivides : Bool := false
  trustProtectedUntilDeath : Bool := false
  deriving Repr, ToJson, FromJson

/-- A single account or separately tested beneficiary share after look-through.
    Secure death-rule applicability is determined externally for protected contracts. -/
structure PlanMaturity where
  born : Date := ⟨1952,2,1⟩
  retirementOwnerBP : Nat := 0
  except409d : Bool := false
  retired : Option Nat := none
  designatedRoth : Bool := false
  ira : Bool := false
  publicOrChurch : Bool := false
  uniformEarlier : Bool := false
  definedBenefit : Bool := false
  validAdjustedUniformTableBalanceCents : Option Nat := none
  death : Option Date := none
  annuityDeemedBegunBeforeDeath : Bool := false
  secureDeathRulesInForce : Bool := true
  successor : PlanRecipient := {}
  waiver2020Arrangement : Bool := false
  commercialAnnuity : Bool := false
  constantAnnualRiseBP : Nat := 0
  consideration : Nat := 0
  previousPayments : Nat := 0
  deriving Repr, ToJson, FromJson

def halfYear (b : Date) := b.year + if b.month > 6 then 71 else 70

def ageYear401 (b : Date) :=
  if b.stamp < 19490701 then halfYear b else
    b.year + if b.year ≤ 1950 then 72 else if b.year ≤ 1959 then 73 else 75

def fixedAge401 (p : PlanMaturity) :=
  p.ira || p.uniformEarlier || (!p.publicOrChurch && !p.except409d && p.retirementOwnerBP > 500)

def rbd401 (p : PlanMaturity) : Option Date := do
  guard p.born.valid
  let mode := if p.designatedRoth then Retirement.Arrangement.designatedRoth
    else if fixedAge401 p then .ira else .publicOrChurch
  Retirement.first mode p.retirementOwnerBP (ageYear401 p.born) p.retired

def ownerMinimum2025 (p : PlanMaturity) : Option Nat := do
  let balance ← p.validAdjustedUniformTableBalanceCents
  guard (p.born.valid && p.death.isNone && !p.definedBenefit)
  if (rbd401 p).any (fun t => t.year ≤ 2026) then
    return Retirement.annualRequired (2025 - p.born.year) [balance]
  else return 0

def beganAtDeath (p : PlanMaturity) :=
  p.death.any (fun d => p.annuityDeemedBegunBeforeDeath ||
    (rbd401 p).any (fun first => first.stamp ≤ d.stamp))

def secureDC (p : PlanMaturity) :=
  !p.definedBenefit && p.secureDeathRulesInForce && p.death.any (fun d => d.year ≥ 2020)

def minorChild401 (p : PlanMaturity) :=
  p.successor.employeeChild && p.death.any (fun d =>
    p.successor.born.stamp ≤ d.stamp && d.stamp < (ISO.afterMonths p.successor.born 252).stamp)

def closeAge401 (p : PlanMaturity) : Bool :=
  decide (p.successor.born.stamp ≤ (ISO.afterMonths p.born 120).stamp)

def edbOther401 (p : PlanMaturity) :=
  p.successor.spouse || p.successor.disabled72 || p.successor.chronicWithRequiredCertification || closeAge401 p

def eligibleBeneficiary401 (p : PlanMaturity) :=
  p.death.isSome && p.successor.designated && (edbOther401 p || minorChild401 p)

def lifeMethod401 (p : PlanMaturity) :=
  p.death.isSome && p.successor.designated && (p.successor.appliesLifeException || beganAtDeath p) &&
    (!secureDC p || eligibleBeneficiary401 p)

def startBeneficiaryBy (p : PlanMaturity) : Option Date := do
  let d ← p.death
  guard (lifeMethod401 p || beganAtDeath p)
  let y := if !beganAtDeath p && p.successor.spouse then max (d.year + 1) (ageYear401 p.born) else d.year + 1
  return ⟨y,12,31⟩

def fullBeneficiaryBy (p : PlanMaturity) : Option Date := do
  let d ← p.death
  guard (d.valid && p.born.valid && (!p.successor.designated || p.successor.born.valid))
  if secureDC p && p.successor.designated then
    if !lifeMethod401 p then return ⟨d.year + 10,12,31⟩
    let subsequent := p.successor.edbDeathAfterLifeStart
    if minorChild401 p && !edbOther401 p then
      let majority := p.successor.born.year + 21
      return ⟨min majority (subsequent.map (·.year) |>.getD majority) + 10,12,31⟩
    let e ← subsequent
    return ⟨e.year + 10,12,31⟩
  guard (!beganAtDeath p && !lifeMethod401 p)
  let skip := p.waiver2020Arrangement && d.year < 2020 && 2020 ≤ d.year + 5
  return ⟨d.year + (if skip then 6 else 5),12,31⟩

def mandatoryPayoutRows (p : PlanMaturity) : List Finding :=
  let q := p.successor
  let first := rbd401 p
  let minimum := ownerMinimum2025 p
  let died := p.death.isSome
  let after := beganAtDeath p
  let edb := eligibleBeneficiary401 p
  let dc := secureDC p
  let stretch := lifeMethod401 p
  let five := !after && !stretch && !(dc && q.designated)
  let ten := dc && q.designated && !stretch
  let childTen := dc && stretch && minorChild401 p && !edbOther401 p
  let successor := dc && stretch && q.edbDeathAfterLifeStart.isSome
  let endDate := fullBeneficiaryBy p
  let ageYear := ageYear401 p.born
  let fixedAge := fixedAge401 p
  let trust := dc && q.trustBeneficiaries > 1 && q.trustAllDesignatedIncludingPermittedCharities &&
    q.trustHasDisabledOrIllEDB
  let spouse := stretch && q.spouse && q.spouseEmployeeElection
  let rule := instructionIf true
  [instructionIf (!p.designatedRoth) "Include qualified plan terms distributing the whole interest." ++ instructionIf p.designatedRoth "Lifetime minimum waived for designated Roth under §402A(d)(5).",
   optionalDate first,
   centsIf minimum.isSome (minimum.getD 0) ++ instructionIf first.isSome "Payments may instead begin by this date and extend no longer than the applicable life or joint expectancy.",
   instructionIf after "Preserve speed of post-commencement distributions.",
   optionalDate (if after then first else none),
   optionalDate p.death,
   instructionIf after "Annual distributions continue at least as rapidly. A concurrent ten-year ceiling does not suspend those distributions.",
   optionalDate (if five then endDate else none),
   instructionIf stretch "Life-expectancy alternative to the pre-commencement full-payout rule.",
   instructionIf q.designated "Payable to or for the designated individual.",
   instructionIf stretch "Life or regulatory life expectancy of the beneficiary.",
   optionalDate (startBeneficiaryBy p),
   instructionIf stretch "Treat portion as distributed on timely commencement for the five-year rule.",
   instructionIf spouse "Apply surviving spouse election.",
   instructionIf spouse "Treat spouse as employee for the life method.",
   countIf spouse ageYear,
   instructionIf spouse "Apply employee death rule again if spouse dies before commencement.",
   instructionIf spouse "Give timely notice to plan administrator under prescribed procedure. Election irrevocable except with consent.",
   rule "Determine statutory required beginning date.",
   optionalDate first,
   countIf true ageYear,
   countIf (p.retired.isSome && !fixedAge) (p.retired.getD 0),
   instructionIf fixedAge "Retirement delay unavailable.",
   instructionIf (fixedAge && !p.ira && !p.uniformEarlier) "Apply §416 ownership in the plan year ending in the applicable age year. §409(d) excepted.",
   instructionIf p.ira "IRA required beginning determined by age alone.",
   instructionIf (p.definedBenefit && !fixedAge && !p.publicOrChurch && p.retired.any (· > halfYear p.born)) "Actuarial increase required for the period of nonreceipt after age 70½.",
   instructionIf p.publicOrChurch "Disregard ownership bar and actuarial increase. Include qualifying church-controlled employees.",
   countIf (p.born.year ≥ 1951 && p.born.year ≤ 1959) 73 ++ reviewIf (p.born.year == 1959) "1959 cohort uses proposed regulation resolving overlapping age ranges. Check resolution before payment.",
   countIf (p.born.year ≥ 1960) 75,
   rule "Outside life annuities redetermine employee and spouse expectancy at most annually.",
   instructionIf died "Test the individual designated for this interest.",
   instructionIf q.designated "Individual designated by employee.",
   instructionIf edb "Eligible designated beneficiary at death.",
   instructionIf (edb && q.spouse) "Surviving spouse.",
   instructionIf (edb && minorChild401 p) "Employee's own minor child.",
   instructionIf (edb && q.disabled72) "Disabled under §72(m)(7).",
   instructionIf (edb && q.chronicWithRequiredCertification) "Chronically ill with any required indefinite lengthy inability certification.",
   instructionIf (edb && closeAge401 p) "At most ten years younger.",
   optionalDate p.death,
   optionalDate (if childTen then endDate else none),
   instructionIf q.revertsToSpouse "Attribute permitted child payments becoming payable to surviving spouse at majority or designated event to that spouse.",
   rule "Incidental death benefit distribution counts as a minimum distribution.",
   instructionIf dc "Apply defined contribution death rules to undistributed interest.",
   instructionIf (dc && !q.designated) "No designated beneficiary. Retain pre-commencement five-year or post-commencement rapidity rule.",
   optionalDate (if ten then endDate else none),
   instructionIf (ten && after) "Apply ten-year outer limit alongside continued annual payments.",
   instructionIf (dc && edb) "Only eligible designated beneficiaries can use the life exception.",
   optionalDate (if successor then endDate else none),
   instructionIf trust "Apply special multi-beneficiary trust rules.",
   instructionIf (trust && q.trustImmediatelyDivides) "Separate trusts immediately at death.",
   instructionIf (trust && q.trustProtectedUntilDeath) "Defer rights of other beneficiaries until protected beneficiaries die.",
   instructionIf (trust && q.trustImmediatelyDivides) "Apply life exception separately to disabled or chronically ill beneficiary's share." ++ instructionIf (trust && q.trustProtectedUntilDeath) "Life exception for protected interest. Other recipients succeed to the eligible beneficiary.",
   instructionIf trust "Applicable multi-beneficiary trust.",
   countIf trust q.trustBeneficiaries,
   instructionIf trust "Counted recipients satisfy designated beneficiary test.",
   instructionIf trust "Includes protected disabled or chronically ill individual.",
   instructionIf (trust && q.trustProtectedUntilDeath) "Count §408(d)(8)(B)(i) charities as designated for this trust test.",
   instructionIf dc "Treat §402(c)(8)(B) eligible plans other than specified defined benefit arrangements as defined contribution.",
   instructionIf p.waiver2020Arrangement "Waive 2020 required payments.",
   instructionIf p.waiver2020Arrangement "Include qualified and §403 defined contribution plans.",
   instructionIf p.waiver2020Arrangement "Include government §457(b) defined contribution plans.",
   instructionIf p.waiver2020Arrangement "Include individual retirement plans.",
   instructionIf p.waiver2020Arrangement "Waive unpaid initial distribution otherwise due in 2020.",
   instructionIf (p.waiver2020Arrangement && first.any (fun d => d.year == 2020)) "April 1, 2020 first due date.",
   instructionIf p.waiver2020Arrangement "Apply to portion unpaid before January 1, 2020.",
   instructionIf p.waiver2020Arrangement "Resume distribution rules after waiver year.",
   instructionIf p.waiver2020Arrangement "Keep ordinary required beginning date.",
   optionalDate (if five && p.waiver2020Arrangement then endDate else none),
   instructionIf p.commercialAnnuity "Commercial annuity issued with eligible plan may contain listed terms.",
   ratioIf (p.commercialAnnuity && p.constantAnnualRiseBP < 500) p.constantAnnualRiseBP 10000,
   instructionIf p.commercialAnnuity "Allow either form of permitted lump sum.",
   instructionIf p.commercialAnnuity "Commute or shorten using issuer's reasonable good-faith actuarial assumptions.",
   instructionIf p.commercialAnnuity "Accelerate payments due in next twelve months, regardless of later reduction.",
   instructionIf p.commercialAnnuity "Allow experience dividend under reasonable good-faith assumptions and initial factors.",
   amountIf p.commercialAnnuity (p.consideration - p.previousPayments)]

def inheritedPlanAdult (day : Nat) : PlanMaturity :=
  { born := ⟨1951,6,1⟩, retirementOwnerBP := 501, death := some ⟨2025,4,day⟩,
    successor := { designated := true, employeeChild := true } }

def inheritedPlanMinor : PlanMaturity :=
  { inheritedPlanAdult 2 with
    successor := { designated := true, employeeChild := true, born := ⟨2010,12,3⟩ } }

theorem death_on_rbd_combines_annual_and_ten_year_payments :
    startBeneficiaryBy (inheritedPlanAdult 1) = some ⟨2026,12,31⟩ ∧
    fullBeneficiaryBy (inheritedPlanAdult 1) = some ⟨2035,12,31⟩ ∧
    startBeneficiaryBy { inheritedPlanAdult 1 with death := some ⟨2025,3,31⟩ } = none := by decide +kernel

theorem child_life_ceiling_begins_at_majority :
    fullBeneficiaryBy inheritedPlanMinor = some ⟨2041,12,31⟩ ∧
    startBeneficiaryBy inheritedPlanMinor = some ⟨2026,12,31⟩ := by decide +kernel

def stillWorkingAt73 (bp : Nat) : PlanMaturity :=
  { retirementOwnerBP := bp, validAdjustedUniformTableBalanceCents := some 26500001 }

theorem five_percent_exactly_retains_retirement_delay :
    ownerMinimum2025 (stillWorkingAt73 500) = some 0 ∧
    ownerMinimum2025 (stillWorkingAt73 501) = some 1000001 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
