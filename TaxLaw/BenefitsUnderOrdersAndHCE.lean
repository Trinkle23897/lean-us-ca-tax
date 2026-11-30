import TaxLaw.PensionSponsorsAndSharedControl

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

structure FamilyPensionOrder where
  supportOrPropertyUnderDomesticLaw : Bool
  rightsToPermittedPayee : Bool
  namesAddressesAmountsTermPlans : Bool
  permissibleForm : Bool
  noIncreaseOrEarlierRightsViolation : Bool
  formerSpouseSurvivorPortion : Bool
  monthsMarried : Nat
  requiresEarlyPayment : Bool
  noSubsidyOrNewSurvivor : Bool
  firstEntitlement : Date
  birth : Date
  firstBenefitOnSeverance : Date
  planDiscountBP : Option Nat
  specialPublicChurch457 : Bool
  firstRequiredPayment : Date
  determined : Option Date
  evaluatedOn : Date
  heldIncludingInterest : Nat
  deriving Repr, ToJson, FromJson

def earliestOrderPayment (p : FamilyPensionOrder) :=
  let fifty := ISO.afterMonths p.birth 600
  let later := if fifty.stamp > p.firstBenefitOnSeverance.stamp then fifty else p.firstBenefitOnSeverance
  if later.stamp < p.firstEntitlement.stamp then later else p.firstEntitlement

def createsAlternateRight (p : FamilyPensionOrder) :=
  p.supportOrPropertyUnderDomesticLaw && p.rightsToPermittedPayee

def qualifyingOrder (p : FamilyPensionOrder) :=
  createsAlternateRight p && p.namesAddressesAmountsTermPlans && p.permissibleForm &&
    p.noIncreaseOrEarlierRightsViolation && (!p.requiresEarlyPayment ||
      (p.noSubsidyOrNewSurvivor && (earliestOrderPayment p).stamp ≤ p.firstRequiredPayment.stamp))

def orderProspectiveOn (p : FamilyPensionOrder) := ISO.afterMonths p.firstRequiredPayment 18

def payOrderSegregation (p : FamilyPensionOrder) : Option Bool :=
  if p.determined.any (fun d => d.valid && d.stamp ≤ p.evaluatedOn.stamp &&
    d.stamp < (orderProspectiveOn p).stamp) then some (qualifyingOrder p)
  else if (orderProspectiveOn p).stamp ≤ p.evaluatedOn.stamp then some false else none

def orderQualificationRows (p : FamilyPensionOrder) : List Finding :=
  let rule := instructionIf true
  let basic := createsAlternateRight p
  let regular := qualifyingOrder p
  let former := regular && p.formerSpouseSurvivorPortion
  let closed := (orderProspectiveOn p).stamp ≤ p.evaluatedOn.stamp
  let resolved := p.determined.any (fun d => d.valid && d.stamp ≤ p.evaluatedOn.stamp)
  let late := resolved && p.determined.any (fun d => (orderProspectiveOn p).stamp ≤ d.stamp)
  let released := payOrderSegregation p
  let paid := released == some true
  let other := released == some false
  [rule "Apply the anti-alienation order rules.",
   instructionIf regular "Recognize the qualified domestic relations order.",
   instructionIf basic "Require creation, recognition or assignment of an alternate benefit right.",
   instructionIf regular "Require specified details and benefit safeguards.",
   rule "Include judgments, decrees, orders and approved property settlements.",
   rule "Require child support, alimony or marital property rights.",
   rule "Require domestic relations law of a state or tribe, including community property rules.",
   rule "Include tribal government, subdivision, agency and instrumentality law.",
   rule "Specify order content clearly.",
   rule "Identify participant and alternate payees with required addresses.",
   rule "Specify amounts, percentages or a determinable formula.",
   rule "Specify payment count or period.",
   rule "Name each plan.",
   rule "Enforce all benefit safeguards.",
   rule "Require available forms and options.",
   rule "Prohibit increased actuarial value.",
   rule "Protect amounts due under earlier qualified orders.",
   rule "Permit authorized early distribution mechanics.",
   dateIf p.requiresEarlyPayment (earliestOrderPayment p),
   rule "Use current retirement and actual accrued benefit without early subsidies.",
   rule "Use a permitted form excluding joint survivor rights for a later spouse of the payee.",
   ratioIf p.requiresEarlyPayment (p.planDiscountBP.getD 500) 10000,
   dateIf p.requiresEarlyPayment (earliestOrderPayment p),
   dateIf p.requiresEarlyPayment p.firstEntitlement,
   rule "Compare with the later of these two dates.",
   dateIf p.requiresEarlyPayment (ISO.afterMonths p.birth 600),
   dateIf p.requiresEarlyPayment p.firstBenefitOnSeverance,
   rule "Apply survivor allocations only as the order provides.",
   instructionIf former "Substitute former spouse as survivor under 401(a)(11) and 417 to the ordered extent.",
   instructionIf (former && p.monthsMarried ≥ 12) "Treat section 417(d) duration as met.",
   rule "Administer received orders promptly.",
   rule "Notify participants and alternate payees of receipt and procedures for decision.",
   rule "Decide qualification within a reasonable time and notify the parties.",
   rule "Maintain reasonable written determination and payment procedures.",
   amountIf true p.heldIncludingInterest ++ instructionIf true "Segregate potentially payable sums during determination.",
   amountIf paid p.heldIncludingInterest ++ instructionIf paid "Release to the qualified payee with interest.",
   instructionIf other "Release to original payees after rejection or expiration.",
   instructionIf (resolved && !regular) "Order is disqualified.",
   instructionIf (!resolved && closed) "Order remains unresolved at expiration.",
   amountIf other p.heldIncludingInterest,
   instructionIf (regular && late) "Apply a later qualification determination prospectively only.",
   dateIf true (orderProspectiveOn p) ++ instructionIf true "Measure eighteen months beginning with the first payment required by the order.",
   rule "Include spouse, former spouse, child or other dependent of participant as recognized payee.",
   rule "Restrict to plans subject to 401(a)(13), generally extending treatment to qualifying 403(b) distributions.",
   rule "Preserve specified plan requirements on payment to an alternate payee.",
   instructionIf (basic && p.specialPublicChurch457) "Deem distribution under a governmental, church or eligible 457(b) plan made under a qualified order.",
   instructionIf (basic && p.specialPublicChurch457) "Apply 402(e)(1)(A) recipient treatment for eligible deferred compensation payments.",
   rule "Require Labor and Treasury consultation on regulations."]

def decisionOnFormerSpouse (day : Nat) : FamilyPensionOrder :=
  ⟨true,true,true,true,true,true,126,true,true,⟨2035,5,4⟩,⟨1971,3,5⟩,⟨2023,7,1⟩,
    none,false,⟨2024,4,17⟩,some ⟨2025,10,day⟩,⟨2025,10,30⟩,19500⟩

theorem overdue_order_cannot_move_earlier_pension_rights :
    payOrderSegregation (decisionOnFormerSpouse 16) = some true ∧
    payOrderSegregation (decisionOnFormerSpouse 17) = some false ∧
    qualifyingOrder (decisionOnFormerSpouse 17) = true := by decide +kernel

structure EmployerAndLine where
  pay415In2024 : Nat
  ownerNowOrPrior : Bool := false
  employerElectsTopGroup : Bool := false
  inTopTwentyAfterOmissions : Bool := false
  former : Bool := false
  highOnLeavingOrAfter55 : Bool := false
  nonresidentWithoutUSWages : Bool := false
  bonaFideLineAndNotified : Bool := false
  meetsGuidelinesOrDetermination : Bool := false
  priorSafeWithPermittedShifts : Bool := false
  affiliatedServices : Bool := false
  totalWorkers : Nat := 0
  totalHCE : Nat := 0
  lineWorkers : Nat := 0
  lineHCE : Nat := 0
  solelyForLineHCE : Nat := 0
  compensation415 : Nat := 0
  electedSalaryReductionOmission : Nat := 0
  deriving Repr, FromJson, ToJson

def workerHCE414 (x : EmployerAndLine) :=
  !x.nonresidentWithoutUSWages && (if x.former then x.highOnLeavingOrAfter55
    else x.ownerNowOrPrior || (x.pay415In2024 > 155000 &&
      (!x.employerElectsTopGroup || x.inTopTwentyAfterOmissions)))

def hceLineSafe (x : EmployerAndLine) :=
  let line := x.lineHCE*x.totalWorkers
  let all := x.totalHCE*x.lineWorkers
  x.priorSafeWithPermittedShifts ||
    (line ≤ 2*all && (2*line ≥ all || x.solelyForLineHCE*10 ≥ x.totalHCE))

def separateBusinessLine (x : EmployerAndLine) :=
  x.lineWorkers ≥ 50 && x.lineWorkers ≤ x.totalWorkers && x.solelyForLineHCE ≤ x.lineHCE &&
  x.lineHCE ≤ x.lineWorkers && x.lineHCE ≤ x.totalHCE && x.totalHCE ≤ x.totalWorkers &&
  x.bonaFideLineAndNotified && !x.affiliatedServices && (x.meetsGuidelinesOrDetermination || hceLineSafe x)

def workforceAndLinesRows (x : EmployerAndLine) : List Finding :=
  let rule := instructionIf true
  let safe := hceLineSafe x && separateBusinessLine x
  [instructionIf (workerHCE414 x) "Classify as highly compensated.",
   instructionIf x.ownerNowOrPrior "Apply five-percent ownership in either determination or prior year.",
   rule "Apply compensation and elected ranking to the prior year.",
   amountIf true 155000 ++ instructionIf true "For a calendar 2025 determination require 2024 pay strictly above the 2024 threshold.",
   instructionIf x.employerElectsTopGroup "Require membership in the prior top-paid group.",
   amountIf true 160000 ++ instructionIf true "Index the threshold for 2025 compensation under 415(d) from the September 1996 quarter.",
   rule "Use 416(i)(1) ownership at any time of year.",
   rule "Use the highest paid twenty percent.",
   amountIf true x.pay415In2024,
   rule "Apply workforce exclusions to headcount for top-paid group and lines of business.",
   rule "Exclude less than six months of service.",
   rule "Exclude normal weekly schedules below 17.5 hours.",
   rule "Exclude normal annual service of at most six months.",
   rule "Exclude workers younger than 21.",
   rule "Exclude the specified Labor-recognized bargaining unit unless otherwise prescribed.",
   rule "Allow elected reductions in age and service exclusion thresholds.",
   rule "Test former employees by earlier classification.",
   rule "Include those highly compensated on separation.",
   rule "Include those highly compensated anytime after age 55.",
   rule "Apply aggregation and lease rules first.",
   instructionIf x.nonresidentWithoutUSWages "Omit nonresident aliens lacking US-source earned pay from the employer.",
   rule "Require current paragraph (1) status before treating church workers as officers, supervisors or HCEs.",
   instructionIf (separateBusinessLine x) "Permit separate coverage testing under 129(d)(8) and 410(b) for bona fide business separation.",
   rule "Apply mandatory conditions.",
   countIf true x.lineWorkers ++ instructionIf true "Require at least fifty after headcount exclusions.",
   rule "Notify Treasury of separate treatment.",
   rule "Meet guidelines or obtain qualification determination unless exempted.",
   instructionIf safe "Waive guideline or determination requirement.",
   rule "Test at least half the employer HCE percentage.",
   rule "Test at most twice that percentage.",
   ratioIf (x.totalWorkers > 0) x.totalHCE x.totalWorkers ++ instructionIf true "Waive the lower bound if at least ten percent of employer HCEs serve only this line.",
   rule "Accept preceding safe harbor when shifts qualify.",
   rule "Permit de minimis shifts.",
   rule "Alternatively permit substantially proportionate HCE shifts.",
   ratioIf (x.lineWorkers > 0) x.lineHCE x.lineWorkers,
   rule "Attribute benefits to the line where earned.",
   rule "Require assignment rules by regulation.",
   rule "Allocate headquarters personnel.",
   rule "Address multi-line workers and workers outside qualifying lines.",
   rule "Include geographically separate operating units with bona fide separate operation.",
   instructionIf x.affiliatedServices "Disallow separate-line relief for affiliated service groups.",
   rule "Use the compensation rules where specifically incorporated.",
   amountIf true x.compensation415,
   amountIf true (x.compensation415-x.electedSalaryReductionOmission) ++ instructionIf true "Permit omission of specified excluded deferrals.",
   rule "Allow regulated alternatives only if nondiscriminatory.",
   rule "Require express statutory reference.",
   rule "Combine controlled, commonly controlled and affiliated service groups for fringe benefits subject to antiavoidance.",
   rule "Apply to 79, 106, 117(d), 125, 127, 129, 132, 137, 274(j), 505 and 4980B."]

def testsLine (sole : Nat) : EmployerAndLine :=
  {pay415In2024 := 155001, bonaFideLineAndNotified := true, totalWorkers := 800,
    totalHCE := 100,lineWorkers := 250,lineHCE := 10, solelyForLineHCE := sole}

theorem service_exclusive_to_line_can_replace_lower_bound :
    workerHCE414 (testsLine 9) = true ∧
    workerHCE414 {testsLine 9 with pay415In2024 := 155000} = false ∧
    separateBusinessLine (testsLine 9) = false ∧ separateBusinessLine (testsLine 10) = true :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
