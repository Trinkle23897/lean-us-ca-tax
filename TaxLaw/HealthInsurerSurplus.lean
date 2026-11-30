import TaxLaw.SmallNonlifeElection

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

structure HealthSurplus where
  health : Insurers.Health
  healthTaxableBefore833Cents : Nat
  firstQualifyingYear : Bool
  annualStatementAssets : Nat
  annualStatementLiabilities : Nat
  openingPriorSurplus : Int
  priorIncomeOrNOLBeforeExempt833AndAnyCarries : Int
  priorExemptInterest : Nat
  costsOtherwiseDeductibleAgainstThatInterest : Nat
  deductions243And245 : Nat
  correspondingProration : Nat
  stateSmallGroup : Nat
  exemptLastYearBefore1987 : Bool
  existedAugust161986 : Bool
  noLaterMaterialChange : Bool
  permittedSuccessor : Bool
  blueCrossShield : Bool
  specialNotForProfitStateLaw : Bool
  hmo : Bool
  deriving Repr, ToJson, FromJson
def legacyHealth (x : HealthSurplus) :=
  x.permittedSuccessor || ((x.blueCrossShield || (x.specialNotForProfitStateLaw && !x.hmo)) &&
    x.existedAugust161986 && x.exemptLastYearBefore1987 && x.noLaterMaterialChange)
def netExemptHealth (x : HealthSurplus) :=
  (x.priorExemptInterest:Int) - x.costsOtherwiseDeductibleAgainstThatInterest +
    x.deductions243And245 - x.correspondingProration
def surplusMovement (x : HealthSurplus) :=
  x.priorIncomeOrNOLBeforeExempt833AndAnyCarries + netExemptHealth x
def annualSurplus (x : HealthSurplus) : Int :=
  if x.firstQualifyingYear then (x.annualStatementAssets:Int)-x.annualStatementLiabilities
  else x.openingPriorSurplus + surplusMovement x
def healthLedgerRows (x : HealthSurplus) : List Finding :=
  let h := x.health
  let opening := annualSurplus x
  let legacy := legacyHealth x
  let verified := opening == h.beginningHealthSurplusAdjusted && legacy == h.legacyUnder833c2or4OrAuthorizedSuccessor &&
    x.correspondingProration ≤ x.deductions243And245 && h.adjustedIndividualAndSmallGroupBP ≤ 10000 && h.communityRatedBP ≤ 10000
  let ok := verified && Insurers.stockStatus h
  let old := ok && legacy
  let newOrg := ok && Insurers.stockStatus {h with legacyUnder833c2or4OrAuthorizedSuccessor := false}
  let special := ok && Insurers.qualifySpecial h
  let adjust := ok && !x.firstQualifyingYear
  let move := surplusMovement x
  let paid := h.healthClaimsAndCostPlus+h.claimOrContractAdmin
  let amount := Insurers.blueAmount h x.healthTaxableBefore833Cents
  let stateEntity := x.specialNotForProfitStateLaw && !x.blueCrossShield && !x.hmo
  [instructionIf ok "Qualifying health organization." ++
     reviewIf (!verified) "Check the policy and premium ratios, prior adjusted surplus and organizational history.",
   instructionIf ok "Use stock insurance company taxation.",centsIf ok amount,
   ratioIf ok (if special then 100 else 80) 100,
   centsIf special ((25*(paid:Int)-100*opening).toNat),centsIf special (25*paid),
   amountIf special h.healthClaimsAndCostPlus,amountIf special h.claimOrContractAdmin,balanceIf special opening,
   centsIf special x.healthTaxableBefore833Cents,
   balanceIf ok opening,balanceIf adjust x.openingPriorSurplus,amountIf (adjust && move > 0) move.toNat,
   amountIf (adjust && move < 0) (-move).toNat,
   balanceIf (old && x.firstQualifyingYear) opening,amountIf adjust move.toNat,
   instructionIf adjust "Exclude the §833 deduction.",instructionIf adjust "Exclude all carrybacks and carryforwards.",
   balanceIf adjust (netExemptHealth x),amountIf adjust (-move).toNat,balanceIf adjust (netExemptHealth x),
   balanceIf adjust ((x.priorExemptInterest:Int)-x.costsOtherwiseDeductibleAgainstThatInterest),
   amountIf adjust x.deductions243And245,amountIf adjust x.correspondingProration,
   instructionIf ok "Limit the computations to health-related business.",
   instructionIf ok "Classify the organization.",instructionIf old "Grandfathered health plan.",
   instructionIf newOrg "Meets the annual tests.",
   instructionIf (old && !x.permittedSuccessor) "Qualifying existing organization.",
   instructionIf (verified && x.existedAugust161986) "In existence August 16, 1986.",
   instructionIf (verified && x.exemptLastYearBefore1987) "Exempt in last year starting before 1987.",
   instructionIf (verified && x.noLaterMaterialChange) "No material operating or structural change.",
   instructionIf (old && x.permittedSuccessor) "Permitted successor, merger or consolidation.",
   instructionIf newOrg "All six organizational tests met.",
   instructionIf h.substantiallyAllHealth "Substantially all activities provide health insurance.",
   ratioIf verified h.adjustedIndividualAndSmallGroupBP 10000,
   instructionIf h.fullYearOpenConversions "Continuous open enrollment including conversions.",
   instructionIf h.equalFullHighRiskAndUnder65Coverage "Equal high-risk pricing and coverage with the statutory exceptions.",
   ratioIf verified h.communityRatedBP 10000,instructionIf (!h.privateInurement) "No private inurement.",
   countIf verified (min 15 x.stateSmallGroup),countIf verified 15,countIf verified x.stateSmallGroup,
   balanceIf (newOrg && x.firstQualifyingYear) opening,
   instructionIf stateEntity "Apply the existing-organization test as for Blue Cross or Blue Shield.",
   instructionIf stateEntity "Qualifying state-law entity.",
   instructionIf x.specialNotForProfitStateLaw "Organized and governed under the specified state nonprofit law.",
   instructionIf (!x.hmo && !x.blueCrossShield) "Outside both exclusions.",
   ratioIf ok h.adjustedClinicalAndQualityBP 10000 ++
     instructionIf (ok && !special) "Below 85%, deny the surplus deduction and enhanced premium treatment."]

def annualBlueExample (bp : Nat) : HealthSurplus :=
  let h : Insurers.Health := ⟨false,true,1000,true,true,3500,false,bp,1500000,150000,340000⟩
  ⟨h,30000000,false,0,0,302000,23000,10000,1000,8000,2000,30,false,false,false,false,false,false,false⟩
def jointHealthCents (bp : Nat) :=
  (Insurers.casualty (Insurers.blueDemo bp)).toOption.map fun t => t.combinedCents
set_option maxRecDepth 60000 in
theorem health_threshold_changes_both_computations :
    annualSurplus (annualBlueExample 8500) = 340000 ∧
    Insurers.blueAmount (annualBlueExample 8500).health 30000000 = 7250000 ∧
    jointHealthCents 8499 = (jointHealthCents 8500).map (· + 1942500) ∧
    (jointHealthCents 8500).isSome := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
