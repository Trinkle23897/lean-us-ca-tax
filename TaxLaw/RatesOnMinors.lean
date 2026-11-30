import TaxLaw.FederalRateYears
namespace TaxLaw.IncomeDeductionsLaw
open Lean Taxable CodeConstructionLaw

def studentInvestment : ChildAssessment :=
  ⟨ChildRates.share8615 ⟨3800,6000,0⟩ 19 true 110000,⟨false,false,none,110000,0⟩,
    true,true,true,9800,false,false,0,none⟩

def proposedElection (x : ChildAssessment) : Option ParentAmounts :=
  if whose x.who = .checkCustodyOrTie then none else elect false (obtainsElection x)

theorem check_proper_elector (x : ChildAssessment) (a : ParentAmounts) :
    proposedElection x = some a ↔ whose x.who ≠ .checkCustodyOrTie ∧
      ChildRates.candidate (obtainsElection x) ∧
      a = ⟨x.gross - 2700,10 * min 1350 (x.gross-1350),x.preference57a5,true⟩ := by
  unfold proposedElection
  by_cases h : whose x.who = .checkCustodyOrTie
  · simp [h]
  · rw [ite_eq_right h,ChildRates.elected]
    simp [h,obtainsElection]

def selectedName : Chosen → String
  | .joint => "Parents filing jointly."
  | .first => "Use the first parent."
  | .second => "Use the second parent."
  | .checkCustodyOrTie => "Establish custody or resolve the tie."

/-- §1(g)(1)–(7). A minor's amounts and the unaugmented family
    tax are dollars. A valid election displaces the minor's return.
    Keep the separate election charge in cents. -/
def childRows (q : FederalRateFacts) : List EstimateLine :=
  let x := q.childStudy.getD studentInvestment
  let p := x.allocation
  let m := p.child
  let active := q.childStudy.isSome && quantifiedGains q && q.taxpayer.status.isSome &&
    m.taxable == q.amounts.taxable && m.filesJoint == (q.taxpayer == .person .mfj)
  let child := active && minor m
  let chosen := whose x.who
  let resolved := chosen != .checkCustodyOrTie
  let result := proposedElection x
  let elected := child && result.isSome
  let a := result.getD ⟨0,0,0,false⟩
  let still := child && !elected
  let agrees := p.childTax == (rateReadings (standardClass q) q.amounts).2.1.toNat
  let enough := resolved && agrees && x.creditsExclusionsAndDeductionsFixed &&
    x.parentUsesYearEndingInChildYearOrAuthorizedAlternative
  let net := netUnearned m
  let assess := still && enough
  let allocable := p.parentIncludingEntirePool - p.parentAlone
  let share := (allocable*net + pooled p/2)/pooled p
  let augmented := assess && net > 0
  let second := max 1350 (m.directItemsIfItemizing.getD 0)
  let family := baseLine child
  let age := m.age == 18 || (m.age < 24 && m.student)
  let under := 2*m.earned911 ≤ m.support
  let parentBill := x.parentSection1TaxAfterIncomeShift
  [baseLine assess (allocation p) ++
     missingEstimate (q.childStudy.isSome && (!active || (still && !enough)))
       "Reconcile child return, proper parent, applicable year and tax with fixed parent limits.",
   baseLine assess p.childTax,
   baseLine augmented (p.taxOnChildReducedByNet+share),
   baseLine augmented p.taxOnChildReducedByNet,
   baseLine augmented share,
   taxUnless (active && (m.age < 18 || (age && under))) (!m.parentAlive || m.filesJoint)
     "Apply the child-income rule.",
   numbers active m.age,
   taxLine (active && m.age < 18) "Under 18.",
   taxLine (active && m.age ≥ 18 && age) "Age 18, or qualifying student under 24.",
   taxLine (active && m.age ≥ 18 && under) "Earned income at most half of support.",
   taxLine (active && m.parentAlive) "At least one parent living at year end.",
   taxUnless active m.filesJoint "No joint return.",
   family (pooled p),
   baseLine augmented allocable,
   baseLine augmented p.parentIncludingEntirePool,
   baseLine augmented p.parentAlone,
   taxLine (child && x.creditsExclusionsAndDeductionsFixed) "Hold the parent's credits, exclusions and deductions fixed.",
   baseLine augmented share,
   taxLine (child && x.parentUsesYearEndingInChildYearOrAuthorizedAlternative)
     "Use the parent's year ending in this year or the authorized exception.",
   family net,
   family ((m.agiOtherThanEarned911.toNat - m.distributionFromDisabilityTrust652or662) - 1350 - second),
   signedLine child (m.agiOtherThanEarned911 - m.distributionFromDisabilityTrust652or662),
   family (1350+second),
   family 1350,
   family second,
   family net,
   family m.distributionFromDisabilityTrust652or662,
   taxLine (child && resolved) (selectedName chosen) ++
     missingEstimate (child && !resolved) "Check custody or married parents with equal taxable income.",
   taxLine (child && x.who.parentsUnmarried && resolved) (selectedName chosen),
   taxLine (child && !x.who.parentsUnmarried && x.who.separate && resolved) (selectedName chosen),
   taxLine still "Parent supplies the parent's TIN. Include it on the child's filed return.",
   taxLine elected "The parental election applies.",
   taxLine (child && x.onlyDividendsAndInterest) "Only qualifying interest and dividends, including an Alaska PFD.",
   baseLine (child && 1350 < x.gross && x.gross < 13500) x.gross,
   taxUnless child x.estimatedPaymentsOrBackupWithholding "No disqualifying payments or withholding.",
   taxLine (child && resolved && x.responsibleParentElects) (selectedName chosen),
   taxLine elected "Treat the child as having no gross income outside paragraph (7). No §6012 return.",
   taxLine elected "Shift the income, extra tax and preference to the electing parent.",
   baseLine elected a.incomeToParent,
   installmentLine (elected && parentBill.isSome) (100*parentBill.getD 0 + a.extraTaxCents) ++
     missingEstimate (elected && parentBill.isNone) "Recompute parent tax including the shifted income.",
   baseLine (elected && parentBill.isSome) (parentBill.getD 0),
   installmentLine elected a.extraTaxCents,
   baseLine elected a.preferenceToParent,
   taxLine true "Secretary must prescribe necessary or appropriate election regulations."]

end TaxLaw.IncomeDeductionsLaw
