import TaxLaw.QualificationThroughCoverage
import TaxLaw.AnnuityAdditions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California ReceiptsLaw

structure ChangingSeries where
  first : Date
  changed : Date
  born : Date
  benefitedFromSeriesException : Bool
  deathOrDisability : Bool
  safetyDistribution : Bool
  qualifiedExchangeOrRollover : Bool
  combinedStillSatisfies : Bool
  priorTaxForgoneCents : Nat
  interestThroughModificationCents : Nat
  deriving Repr, ToJson, FromJson

def seriesProtected (s : ChangingSeries) :=
  s.qualifiedExchangeOrRollover && s.combinedStillSatisfies

def prematurelyModified (plan : Bool) (s : ChangingSeries) :=
  s.first.valid && s.changed.valid && s.born.valid && s.first.stamp ≤ s.changed.stamp &&
    s.benefitedFromSeriesException && !s.deathOrDisability && !(plan && s.safetyDistribution) &&
    !seriesProtected s && (s.changed.stamp < (ISO.afterMonths s.born 714).stamp ||
                            s.changed.stamp < (ISO.afterMonths s.first 60).stamp)

def recaptureSepp (plan : Bool) (s : ChangingSeries) :=
  if prematurelyModified plan s then s.priorTaxForgoneCents+s.interestThroughModificationCents else 0

def continuingSeries (modified : Date) : ChangingSeries :=
  ⟨⟨2020,5,3⟩,modified,⟨1965,10,1⟩,true,false,false,false,false,300000,42000⟩

theorem modification_after_age_fifty_nine_still_requires_five_years :
    recaptureSepp true (continuingSeries ⟨2025,5,2⟩) = 342000 ∧
    recaptureSepp true (continuingSeries ⟨2025,5,3⟩) = 0 ∧
    recaptureSepp false {continuingSeries ⟨2025,5,2⟩ with
      qualifiedExchangeOrRollover := true, combinedStillSatisfies := true} = 0 := by decide +kernel

structure PolicyOwner where
  individual : Bool
  agentForHuman : Bool := false
  estateAtDeath : Bool := false
  retirementPlan : Bool := false
  funding130d : Bool := false
  terminationHeldUntilFullyPaid : Bool := false
  singlePremium : Bool := false
  purchase : Date
  start : Date
  equalAnnualThroughout : Bool := false
  endSurrender : Nat := 0
  requiredFairMarketValue : Option Nat := none
  allDistributions : Nat := 0
  premiums : Nat := 0
  dividends : Nat := 0
  priorRecognized : Nat := 0
  payment : EarlyContract
  changed : Option ChangingSeries := none
  deriving Repr, ToJson, FromJson

def immediateAnnuity (x : PolicyOwner) :=
  x.singlePremium && x.equalAnnualThroughout && x.start.valid && x.purchase.valid &&
    x.purchase.stamp ≤ x.start.stamp && x.start.stamp ≤ (ISO.afterMonths x.purchase 12).stamp

def entityAccrues (x : PolicyOwner) :=
  !x.payment.mec7702AInsteadOfAnnuity && !x.individual && !x.agentForHuman &&
    !x.estateAtDeath && !x.retirementPlan && !x.funding130d && !x.terminationHeldUntilFullyPaid &&
    !immediateAnnuity x

def imputedContractIncome (x : PolicyOwner) :=
  if entityAccrues x then x.requiredFairMarketValue.getD x.endSurrender +
    x.allDistributions+x.dividends-x.premiums-x.priorRecognized else 0

def policyPenaltyInput (x : PolicyOwner) :=
  {x.payment with
    immediateU4 := immediateAnnuity x, fundingAsset130dIgnoringAssignment := x.funding130d,
    listedE5D := x.retirementPlan || x.payment.listedE5D}

def annuityPenaltyRows (x : PolicyOwner) : List Finding :=
  let t := policyPenaltyInput x
  let ann := !t.mec7702AInsteadOfAnnuity && !entityAccrues x
  let s := x.changed.getD (continuingSeries x.start)
  let prior := ann && x.changed.isSome && s.benefitedFromSeriesException
  let changed := prior && prematurelyModified false s
  let preserved := prior && seriesProtected s
  [shareIf ann (addition72 false t) 1000,
   instructionIf (ann && exemptContract t) "Remove additional tax from this annuity distribution.",
   instructionIf (ann && t.older59Half) "Paid at or after age 59½.",
   instructionIf (ann && t.afterDeathOfHolderOrPrimaryAnnuitant) "Paid after holder death or primary-annuitant death for a nonindividual holder.",
   instructionIf (ann && t.disabled72m7) "Payment attributable to proved disability.",
   instructionIf (ann && t.equalLifePaymentsAtLeastAnnually) "Include equal payments at least annually over single or joint life or expectancy.",
   instructionIf (ann && t.listedE5D) "Use retirement plan rules.",
   instructionIf (ann && t.preAugust141982Investment) "Exempt the pre-August 14, 1982 investment portion.",
   instructionIf (ann && t.fundingAsset130dIgnoringAssignment) "Permit funding assets without a qualified assignment.",
   instructionIf (ann && t.governedByT) "Apply the plan regime including its exceptions.",
   instructionIf (ann && t.immediateU4) "Exempt immediate annuities.",
   instructionIf (ann && t.employerPlanTerminationHeldUntilSeparation) "Exempt a terminated-plan annuity held by the employer until separation.",
   instructionIf (ann && t.paymentsOverLifeSatisfying401a9) "Annuity form is permissible. Deem payments satisfying 401(a)(9) substantially equal.",
   instructionIf changed "Restore the additional tax after premature modification.",
   instructionIf prior "Earlier distributions used the periodic-payment exception.",
   instructionIf changed "Exempt death and disability from modification.",
   dateIf prior (ISO.afterMonths s.first 60),
   dateIf prior (ISO.afterMonths s.born 714),
   centsIf changed (recaptureSepp false s),
   instructionIf preserved "Preserve aggregate treatment of the series.",
   instructionIf prior "Payments made from an annuity contract.",
   instructionIf (prior && s.qualifiedExchangeOrRollover) "Include whole or partial section 1035 exchange.",
   instructionIf preserved "Combine distributions and verify continuing compliance.",
   instructionIf preserved "Disregard the exchange as a series modification."]

def imputedIncomeAndMecRows (x : PolicyOwner) : List Finding :=
  let t := policyPenaltyInput x
  let mec := t.mec7702AInsteadOfAnnuity
  let entity := !mec && !x.individual
  let applyEntity := entityAccrues x
  let immediate := immediateAnnuity x
  let endValue := x.requiredFairMarketValue.getD x.endSurrender
  [instructionIf entity "Look through agents for natural persons.",
   instructionIf applyEntity "Deny annuity status except under subchapter L.",
   amountIf applyEntity (imputedContractIncome x) ++ instructionIf applyEntity "Recognize ordinary income annually.",
   instructionIf x.agentForHuman "Disregard the entity's agency holding.",
   amountIf applyEntity (imputedContractIncome x),
   amountIf applyEntity (endValue+x.allDistributions),
   balanceIf applyEntity ((x.premiums:Int)-x.dividends+x.priorRecognized),
   optionalAmount (if applyEntity then x.requiredFairMarketValue else none),
   balanceIf applyEntity ((x.premiums:Int)-x.dividends),
   instructionIf (entity && !applyEntity) "Exempt this type of holding from current ordinary accrual.",
   instructionIf x.estateAtDeath "Estate acquired the contract by reason of death.",
   instructionIf x.retirementPlan "Include 401(a), 403(a), 403(b), or individual retirement plan contracts.",
   instructionIf x.funding130d "A funding asset need not accompany a qualified assignment.",
   instructionIf x.terminationHeldUntilFullyPaid "Require continued employer holding after plan termination until full payment to employee or beneficiaries.",
   instructionIf immediate "Exempt an immediate annuity.",
   instructionIf immediate "Apply all immediate-annuity conditions.",
   instructionIf x.singlePremium "Require one premium or consideration.",
   dateIf x.purchase.valid (ISO.afterMonths x.purchase 12),
   instructionIf x.equalAnnualThroughout "Require substantially equal installments at least annually throughout.",
   shareIf mec (addition72 false t) 1000,
   instructionIf (mec && exemptContract t) "Exempt this modified endowment payment.",
   instructionIf (mec && t.older59Half) "Age 59½ reached on receipt.",
   instructionIf (mec && t.disabled72m7) "Payment on account of disability.",
   instructionIf (mec && t.equalLifePaymentsAtLeastAnnually) "Equal periodic payments over life or joint lives or expectancies at least annually."]

def businessNonPlanAnnuity (agent : Bool) : PolicyOwner :=
  {individual := false, agentForHuman := agent, purchase := ⟨2021,5,1⟩, start := ⟨2025,1,10⟩,
    endSurrender := 103000, allDistributions := 5000, premiums := 95000, dividends := 750,
    priorRecognized := 7250, payment := endowment false}

theorem principal_determines_nonindividual_accrual :
    imputedContractIncome (businessNonPlanAnnuity false) = 6500 ∧
    imputedContractIncome (businessNonPlanAnnuity true) = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
