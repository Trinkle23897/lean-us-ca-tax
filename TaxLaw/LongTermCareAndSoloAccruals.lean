import TaxLaw.EmployeeProtectionInTrust
import TaxLaw.QualifiedEarlyPlanReceipts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

inductive PlanCareCoverage
  | other | ltc | chronicLife | rider
  deriving Repr, ToJson, FromJson, DecidableEq

structure SupportDuringPlan where
  born : Date := ⟨1966,1,1⟩
  paid : Date := ⟨2025,12,31⟩
  pension : Bool := false
  buildingParticipantByCutoff : Bool := false
  pre1970Trust : Bool := false
  certifiedPre2011Age55 : Bool := false
  qualifiedLifetimeFeature : Bool := false
  qualifiedDirectMove : Bool := false
  qualifiedContractDistribution : Bool := false
  optionEnds : Option Date := none
  product : PlanCareCoverage := .other
  meaningfulProtectedIndexed : Bool := false
  issuerProductDisclosure : Bool := false
  premiumStatementOnFile : Bool := false
  employeeOwnedSelfOrSpouse : Bool := false
  spouseInsured : Bool := false
  joint : Bool := false
  annualPremiums : Nat := 0
  vestedValue : Nat := 0
  usedInYear : Nat := 0
  amount : Nat := 0
  remainingTaxableIfAllDistributed : Nat := 0
  deriving Repr, ToJson, FromJson

def planCareCertified (p : SupportDuringPlan) :=
  p.product != .other && p.meaningfulProtectedIndexed && p.issuerProductDisclosure && p.premiumStatementOnFile

/-- The maximum whole dollars of a new payment. The present-value limit
    and premium limit are applied before subtracting earlier payments. -/
def qualifiedCarePlanPayment (p : SupportDuringPlan) :=
  if p.paid.valid2025 && p.paid.stamp > 20251229 && p.employeeOwnedSelfOrSpouse && planCareCertified p then
    let annual := min 2600 (min p.annualPremiums (p.vestedValue / 10))
    min (min p.amount p.remainingTaxableIfAllDistributed) (annual - p.usedInYear)
  else 0

def coverageTaxException (p : SupportDuringPlan) :=
  (ReceiptsLaw.exemption ⟨p.paid,qualifiedCarePlanPayment p,.longTermCare true p.spouseInsured p.joint⟩).getD 0

def careAndOtherWithdrawals (x : EmployeeFundTrust) (p : SupportDuringPlan) : List Finding :=
  let legacy := p.buildingParticipantByCutoff && p.pre1970Trust && p.certifiedPre2011Age55
  let valid := p.born.valid && p.paid.valid2025
  let ordinaryAge := valid && (ISO.afterMonths p.born 714).stamp ≤ p.paid.stamp
  let earlyAge := valid && (ISO.afterMonths p.born 660).stamp ≤ p.paid.stamp
  let portable := !x.db && p.qualifiedLifetimeFeature && (p.qualifiedDirectMove || p.qualifiedContractDistribution) &&
    p.paid.valid2025 && p.optionEnds.any (fun d => d.valid && Home.ordinal d ≤ Home.ordinal p.paid + 90)
  let certified := planCareCertified p
  let insured := certified && p.employeeOwnedSelfOrSpouse && !x.db
  let allowed := if !x.db then qualifiedCarePlanPayment p else 0
  let rule := instructionIf true
  [instructionIf (p.pension && ordinaryAge) "Allow distribution without separation at age 59½.",
   instructionIf (p.pension && legacy && earlyAge) "Age 55 exception for legacy building multiemployer participants by April 30, 2013.",
   instructionIf legacy "Trust predates January 1970.",
   instructionIf legacy "Written IRS determination before December 31, 2011 while permitting age 55 in-service payment.",
   rule "Military-service death entitles survivors to additional benefits as on resumed service followed by death, except intervening accruals.",
   instructionIf portable "Protect distribution of discontinued lifetime income option despite ordinary restrictions.",
   instructionIf (portable && p.qualifiedDirectMove) "Trustee transfer.",
   instructionIf (portable && p.qualifiedContractDistribution) "Distribute contract.",
   optionalDate p.optionEnds ++ instructionIf portable "No earlier than ninety days before removal.",
   rule "Determine qualified portable income.",
   rule "Direct §401(a)(31)(A) transfer to §402(c)(8)(B) plan.",
   rule "Require specially designed election rights.",
   rule "Rights not uniformly available.",
   rule "Rights to lifetime income feature.",
   rule "Require one permissible guarantee.",
   rule "At least annual lifetime income floor for employee life or joint with designated beneficiary.",
   rule "Alternatively substantially equal annual or more frequent lifetime annuity.",
   rule "Contract purchased and distributed by eligible plan other than individual account or annuity.",
   amountIf true allowed ++ instructionIf (allowed > 0) "Protect distribution against restrictions. Additional tax relief under §72(t)(2)(N) computed separately.",
   amountIf (!x.db) (coverageTaxException p),
   amountIf true allowed,
   amountIf insured p.annualPremiums,
   shareIf insured p.vestedValue 10,
   amountIf insured 2500,
   amountIf insured 2600,
   rule "Index $2,500 base.",
   rule "Apply §1(f)(3) using 2023 reference.",
   rule "Nearest $100.",
   instructionIf certified "Certified long-term care coverage.",
   instructionIf (p.product == .ltc) "§7702B(b) contract covering qualified services.",
   instructionIf (p.product == .chronicLife) "§101(g)(3) life coverage, disregarding (D), for chronic illness risk.",
   instructionIf (p.product == .rider) "§7702B(e) separate contract or rider satisfying (g).",
   instructionIf p.meaningfulProtectedIndexed "Require meaningful home or nursing care aid, inflation adjustment, consumer and termination protections.",
   rule "Apply §402(l)(3)-type pooling and taxable distribution ordering.",
   instructionIf (!p.premiumStatementOnFile) "Filing employee premium statement with plan is mandatory.",
   rule "Issuer statement provided to employee.",
   rule "Name and issuer tax identifier.",
   rule "Certification of coverage type.",
   rule "Employee identified as owner.",
   rule "Identify insured and relationship.",
   amountIf p.premiumStatementOnFile p.annualPremiums,
   rule "Include additional prescribed information.",
   instructionIf (!p.issuerProductDisclosure) "Product-specific disclosure to Treasury with issuer, coverage and required State filing details precedes acceptance.",
   instructionIf (!x.subject411BeforeE2 || x.government) "Omit paragraphs 11 through 15, 19 and 20 where §411 does not separately apply."]

def insuranceAtYearEnd (joint : Bool) : SupportDuringPlan :=
  { born := ⟨1979,2,1⟩, paid := ⟨2025,12,30⟩, product := .rider, meaningfulProtectedIndexed := true,
    issuerProductDisclosure := true, premiumStatementOnFile := true, employeeOwnedSelfOrSpouse := true,
    spouseInsured := true, joint, annualPremiums := 3000, vestedValue := 28000,
    usedInYear := 1100, amount := 1600, remainingTaxableIfAllDistributed := 8000 }

theorem insurance_limit_before_joint_return_exception :
    qualifiedCarePlanPayment (insuranceAtYearEnd false) = 1500 ∧
    coverageTaxException (insuranceAtYearEnd false) = 0 ∧
    coverageTaxException (insuranceAtYearEnd true) = 1500 ∧
    qualifiedCarePlanPayment { insuranceAtYearEnd true with issuerProductDisclosure := false } = 0 := by decide +kernel

structure SelfSponsoredPlan where
  yearEnd : Date := ⟨2025,12,31⟩
  filingExtended : Date := ⟨2026,10,15⟩
  filingUnextended : Date := ⟨2026,4,15⟩
  failureFrom : Date := ⟨2025,1,1⟩
  lastCorrection : Date := ⟨2026,10,15⟩
  correctedOn : Option Date := none
  fullRetroactiveEffect : Bool := false
  adoptedOn : Option Date := none
  requestedRetroactive : Bool := false
  firstDeferral : Option Date := none
  priorPlanYearEnd : Date := ⟨2025,12,31⟩
  amendment : Option Date := none
  improvesPrior : Bool := false
  requirementsPreserved : Bool := false
  increasesMatch : Bool := false
  soleUnincorporated : Bool := false
  soleWorkerFirstCODA : Bool := false
  regulatoryNoProfit : Bool := false
  regulatoryPrior : Bool := false
  regulatoryFormerOwner : Bool := false
  fishing3121 : Bool := false
  materialServices : Bool := false
  net1402BeforeDeductionsAndCreatedProperty : Int := 0
  deduction404 : Nat := 0
  deduction164f : Nat := 0
  separateOrdinaryOwnCreationExcludingGoodwill : Nat := 0
  partner : Bool := false
  profitsOrCapitalBP : Nat := 0
  employerPayIn : Nat := 0
  employeePayIn : Nat := 0
  otherTrustTests : Bool := false
  bankOrApprovedCustodian : Bool := false
  eligibleAnnuityOrInsurerContract : Bool := false
  subordinate : Bool := false
  healthAccount : Bool := false
  ascertainableAndReasonable : Bool := false
  protectedUntilSatisfied : Bool := false
  surplusReverts : Bool := false
  everKeyInContributionYear : Bool := false
  segregatesKeyYears : Bool := false
  totalSinceAccountExPastService : Nat := 0
  medicalSinceAccount : Nat := 0
  lifeSinceAccount : Nat := 0
  secretarySatisfiedEarlyUnionConditions : Bool := false
  deriving Repr, ToJson, FromJson

def adoptsForPriorYear (s : SelfSponsoredPlan) :=
  s.requestedRetroactive && s.yearEnd.valid && s.filingExtended.valid &&
    s.adoptedOn.any (fun d => d.valid && s.yearEnd.stamp < d.stamp && d.stamp ≤ s.filingExtended.stamp)

def firstSoloDeferral (s : SelfSponsoredPlan) :=
  s.soleUnincorporated && s.soleWorkerFirstCODA && adoptsForPriorYear s && s.filingUnextended.valid &&
    s.firstDeferral.any (fun d =>
      d.valid && d.stamp ≤ s.filingUnextended.stamp && s.adoptedOn.any (fun a => a.stamp ≤ d.stamp))

def incomeForOwnerPlan (s : SelfSponsoredPlan) :=
  let personal := if s.materialServices then s.net1402BeforeDeductionsAndCreatedProperty else 0
  (personal + Int.ofNat s.separateOrdinaryOwnCreationExcludingGoodwill -
    Int.ofNat (s.deduction404+s.deduction164f)).toNat

def permittedRetireeHealth (s : SelfSponsoredPlan) :=
  s.subordinate && s.healthAccount && s.ascertainableAndReasonable && s.protectedUntilSatisfied &&
    s.surplusReverts && (!s.everKeyInContributionYear || s.segregatesKeyYears) &&
    4*(s.medicalSinceAccount+s.lifeSinceAccount) ≤ s.totalSinceAccountExPastService

def ownerAndOtherTerms401 (s : SelfSponsoredPlan) : List Finding :=
  let rule := instructionIf true
  let corrective := s.fullRetroactiveEffect && s.failureFrom.valid && s.lastCorrection.valid &&
    s.correctedOn.any (fun d => d.valid && s.failureFrom.stamp ≤ d.stamp && d.stamp ≤ s.lastCorrection.stamp)
  let afterElection := adoptsForPriorYear s
  let soleDeferral := firstSoloDeferral s
  let improvement := s.requestedRetroactive && s.improvesPrior && !s.increasesMatch &&
    s.requirementsPreserved && s.priorPlanYearEnd.valid && s.filingExtended.valid &&
    s.amendment.any (fun d => d.valid && s.priorPlanYearEnd.stamp < d.stamp && d.stamp ≤ s.filingExtended.stamp)
  let earned := incomeForOwnerPlan s
  let self := earned > 0 || s.regulatoryNoProfit || s.regulatoryPrior || s.fishing3121
  let owner := s.regulatoryFormerOwner || (self && (s.soleUnincorporated || (s.partner && s.profitsOrCapitalBP > 1000)))
  let substitute := s.otherTrustTests && (s.bankOrApprovedCustodian || s.eligibleAnnuityOrInsurerContract)
  let medical := permittedRetireeHealth s
  [instructionIf corrective "Effective for whole period from plan implementation or earlier amendment adoption or effect through extended filing or later Treasury date." ++ optionalDate (if corrective then some s.failureFrom else none) ++ optionalDate (if corrective then some s.lastCorrection else none),
   dateIf afterElection s.yearEnd ++ instructionIf soleDeferral "Sole worker-proprietor deferral by unextended filing deadline counts in first plan year.",
   instructionIf improvement "Election for prior plan year benefit increase.",
   instructionIf (s.improvesPrior && !s.increasesMatch) "Prior accrual increase excluding matches.",
   instructionIf s.requirementsPreserved "No other qualification failure.",
   optionalDate (if improvement then some s.filingExtended else none),
   dateIf improvement s.priorPlanYearEnd,
   rule "Apply special definitions.",
   instructionIf self "Treat self-employed individual as employee.",
   amountIf self earned,
   instructionIf s.regulatoryNoProfit "Include absence of net profit if permitted.",
   instructionIf s.regulatoryPrior "Include prior self-employment when permitted.",
   amountIf true earned,
   rule "Require materially income-producing personal services for ordinary net earnings.",
   rule "Disregard §1402(c)(4),(5).",
   rule "Disregard (c)(2) for §3121(d)(3)(A),(C),(D).",
   rule "Exclude exempt amounts and attributable costs.",
   amountIf s.materialServices s.deduction404,
   amountIf s.materialServices s.deduction164f,
   rule "Freeze §1402 at 1962 law for earlier years. Include (c)(6) outside §§419 and 419A.",
   rule "Printed empty intermediate clause.",
   amountIf true s.separateOrdinaryOwnCreationExcludingGoodwill,
   instructionIf owner "Owner-employee.",
   instructionIf (owner && s.soleUnincorporated) "Own entire business.",
   instructionIf (owner && s.partner) "Over ten percent of capital or profits.",
   instructionIf s.regulatoryFormerOwner "Include former owner where permitted.",
   rule "Sole proprietor employs self. Partnership employs qualifying partners.",
   amountIf owner (s.employerPayIn+s.employeePayIn),
   amountIf owner s.employerPayIn,
   amountIf owner s.employeePayIn,
   instructionIf s.fishing3121 "Include covered fisherman.",
   amountIf owner earned ++ instructionIf owner "Contributions must relate to earned income from sponsoring business.",
   rule "Printed empty intermediate clause.",
   instructionIf substitute "Treat eligible custodial account, annuity or authorized insurance-company contract as trust. Exclude ordinary protection policies.",
   instructionIf s.otherTrustTests "Otherwise qualifies except trust form.",
   instructionIf s.bankOrApprovedCustodian "Assets held by §408(n) bank or approved custodian.",
   instructionIf substitute "Treat holder as trustee.",
   rule "Include face-amount certificates. Bar transferable post-1962 contracts unless owned by exempt qualified trustee.",
   instructionIf medical "Allow retiree, spouse and dependent health, sickness, accident and hospital benefits subject to §420.",
   instructionIf s.subordinate "Subordinate to retirement benefits.",
   instructionIf s.healthAccount "Separate account required.",
   instructionIf s.ascertainableAndReasonable "Contributions reasonable and ascertainable.",
   instructionIf s.protectedUntilSatisfied "No diversion before health liabilities satisfied.",
   instructionIf s.surplusReverts "Return residual to employer.",
   instructionIf s.everKeyInContributionYear "Separate key-employee account and post-March-1984 key-year payments only from it.",
   shareIf true s.totalSinceAccountExPastService 4 ++ instructionIf true "Aggregate medical and life contributions. Count §152(f)(1) child through year-end age 26.",
   rule "Qualified pension trust determined exempt after first contribution.",
   rule "Require collective bargaining origin.",
   rule "Earlier payments substantially followed the qualified terms.",
   rule "No jeopardy to beneficiaries before qualification.",
   instructionIf s.secretarySatisfiedEarlyUnionConditions "Relate qualification and §501(a) exemption back to first contribution through ordinary start date."]

def lateSoloEmployer (d : Nat) : SelfSponsoredPlan :=
  { requestedRetroactive := true, adoptedOn := some ⟨2026,3,9⟩,
    soleUnincorporated := true, soleWorkerFirstCODA := true, firstDeferral := some ⟨2026,4,d⟩,
    materialServices := true, net1402BeforeDeductionsAndCreatedProperty := 125000, deduction164f := 8400 }

theorem extension_permits_adoption_but_cannot_defer_first_solo_deposit :
    adoptsForPriorYear (lateSoloEmployer 16) = true ∧
    firstSoloDeferral (lateSoloEmployer 15) = true ∧
    firstSoloDeferral (lateSoloEmployer 16) = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
