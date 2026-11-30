import TaxLaw.PolicyReceiptsAndContractLoans

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

inductive RailContributor
  | employee | representative | employer
  deriving BEq, Repr, FromJson, ToJson

structure RailCost where
  worker : RailContributor
  onlyTierOne86 : Bool
  supplemental2b : Bool
  specified3h4e4h : Bool
  paidYear : Nat
  service : Date
  wagesSubject : Nat
  taxIgnoringManHours : Nat
  taxAtComparableFicaRates : Nat
  tier2After1984 : Nat
  deriving Repr, FromJson, ToJson

def railTransitionRate (t : RailCost) : Nat :=
  if t.worker == .employee then (if t.service.year == 1984 then 275 else 200)
  else if t.service.year == 1984 then 1275 else 1175

def railContributionUnits (t : RailCost) :=
  if t.paidYear > 1984 then t.tier2After1984 * 10000
  else if t.service.stamp < 19811001 then (t.taxIgnoringManHours-t.taxAtComparableFicaRates)*10000
  else railTransitionRate t * t.wagesSubject

def railEmployeeCostUnits (t : RailCost) :=
  if t.onlyTierOne86 || t.supplemental2b || t.specified3h4e4h || t.worker == .employer
  then 0 else railContributionUnits t

def railPensionRows (t : RailCost) : List Finding :=
  let plan := !t.onlyTierOne86
  let modern := t.paidYear > 1984
  let old := plan && !modern && t.service.stamp < 19811001
  let interim := plan && !modern && !old
  let amount := railContributionUnits t
  let allocable := railEmployeeCostUnits t
  [instructionIf plan "Treat Railroad Retirement Act 1974 benefits other than the section 86 Tier 1 amount as section 401(a) benefits.",
   shareIf plan amount 10000,
   shareIf (plan && t.worker == .employee) allocable 10000,
   shareIf (plan && t.worker == .representative) allocable 10000,
   shareIf (plan && t.worker == .employer) amount 10000,
   instructionIf plan "Determine the Tier 2 portion by payment and service period.",
   amountIf (plan && modern) t.tier2After1984,
   instructionIf interim "Use the transitional Tier 2 rates.",
   ratioIf (interim && t.worker == .employee) (railTransitionRate t) 10000,
   ratioIf (interim && t.worker != .employee) (railTransitionRate t) 10000,
   instructionIf (interim && t.service.year == 1984) "Substitute 2.75% for the employee and 12.75% for the representative or employer.",
   amountIf old (t.taxIgnoringManHours-t.taxAtComparableFicaRates),
   amountIf old t.taxIgnoringManHours,
   amountIf old t.taxAtComparableFicaRates,
   shareIf (plan && t.worker != .employer) allocable 10000,
   instructionIf t.supplemental2b "Allocate no employee contribution to supplemental annuity.",
   instructionIf t.specified3h4e4h "Allocate no employee contribution to the specified benefits.",
   instructionIf t.onlyTierOne86 "Determine Tier 1 treatment under section 86(d)(4)."]

structure SurvivorTerms where
  kind : ContractKind72
  fundingAsset : Bool
  entityHolder : Bool
  changedAnnuitant : Bool
  holderDeathOrChange : Date
  started : Bool
  atLeastAsRapid : Bool
  paysAllWithinFiveYears : Bool
  individualDesignated : Bool
  spouseDesignated : Bool
  overLifeOrWithinExpectancy : Bool
  beginsPayout : Option Date
  regulatoryDeadline : Option Date
  deriving Repr, FromJson, ToJson

def survivorLimit (x : SurvivorTerms) :=
  x.regulatoryDeadline.getD (ISO.afterMonths x.holderDeathOrChange 12)

def exemptSurvivorPlan (x : SurvivorTerms) :=
  [ContractKind72.qualifiedTrust, .qualifiedTrustContract, .annuity403a, .annuity403b, .ira].contains x.kind ||
  x.fundingAsset

def beneficiaryPayout (x : SurvivorTerms) :=
  x.individualDesignated && x.overLifeOrWithinExpectancy &&
    x.beginsPayout.any (fun d => d.valid && x.holderDeathOrChange.stamp ≤ d.stamp &&
      d.stamp ≤ (survivorLimit x).stamp)

def preservesAnnuity (x : SurvivorTerms) :=
  exemptSurvivorPlan x || (x.individualDesignated && x.spouseDesignated) || beneficiaryPayout x ||
    (if x.started then x.atLeastAsRapid else x.paysAllWithinFiveYears)

def survivorPaymentRows (x : SurvivorTerms) : List Finding :=
  let trust := x.kind == .qualifiedTrust || x.kind == .qualifiedTrustContract
  let exception := exemptSurvivorPlan x
  let designated := !exception && x.individualDesignated
  let spouse := designated && x.spouseDesignated
  let applies := !exception && !spouse
  let latest := survivorLimit x
  let protectedPayout := applies && beneficiaryPayout x
  let conforms := preservesAnnuity x
  [instructionIf (applies && !conforms) "Deny annuity status if the contract lacks the required survivor payout terms.",
   instructionIf (applies && x.started) "Require remaining payments at least as rapid as the method at death.",
   dateIf (applies && !x.started) (ISO.afterMonths x.holderDeathOrChange 60),
   instructionIf protectedPayout "Apply special treatment for this designated beneficiary's portion.",
   instructionIf designated "Interest payable to or for a designated beneficiary.",
   instructionIf (designated && x.overLifeOrWithinExpectancy) "Use regulated life or shorter expectancy period.",
   dateIf designated latest,
   optionalDate (if protectedPayout then x.beginsPayout else none),
   instructionIf spouse "Substitute the surviving spouse as holder.",
   instructionIf x.individualDesignated "Only an individual designated by the holder is a designated beneficiary.",
   instructionIf exception "Waive section 72(s) requirements.",
   instructionIf (trust || x.kind == .annuity403a) "Include the specified employer-plan arrangements.",
   instructionIf trust "Include exempt section 401(a) trust plans.",
   instructionIf (x.kind == .annuity403a) "Include section 403(a) plan.",
   instructionIf (x.kind == .annuity403b) "Include section 403(b) contract.",
   instructionIf (x.kind == .ira) "Include the IRA or an annuity provided under it.",
   instructionIf x.fundingAsset "Ignore absence of a qualified assignment under section 130(d).",
   instructionIf x.entityHolder "Attribute holding to the primary annuitant.",
   instructionIf x.entityHolder "Identify the life most important to amount or timing.",
   dateIf (x.entityHolder && x.changedAnnuitant) x.holderDeathOrChange]

def beneficiaryAnniversary (day : Nat) : SurvivorTerms :=
  ⟨.annuity,false,true,true,⟨2024,10,4⟩,false,false,false,true,false,true,some ⟨2025,10,day⟩,none⟩

theorem beneficiary_changes_at_first_anniversary :
    preservesAnnuity (beneficiaryAnniversary 4) = true ∧
    preservesAnnuity (beneficiaryAnniversary 5) = false ∧
    preservesAnnuity {beneficiaryAnniversary 5 with spouseDesignated := true} = true := by decide +kernel

structure ForeignPensionCost where
  usAtDistribution : Bool
  otherwiseBasis : Nat
  contribution : Nat
  nonresidentWhenWorking : Bool
  foreignSource : Bool
  untaxedButTaxableInCash : Bool
  earnings : Nat
  nonresidentAtAccrual : Bool
  earningsUntaxedEverywhere : Bool
  deriving Repr, FromJson, ToJson

def excludedForeignPay (x : ForeignPensionCost) :=
  x.usAtDistribution && x.nonresidentWhenWorking && x.foreignSource && x.untaxedButTaxableInCash
def excludedForeignEarnings (x : ForeignPensionCost) :=
  x.usAtDistribution && x.nonresidentAtAccrual && x.earningsUntaxedEverywhere
def netForeignInvestment (x : ForeignPensionCost) :=
  x.otherwiseBasis - (if excludedForeignPay x then x.contribution else 0) -
    (if excludedForeignEarnings x then x.earnings else 0)

def foreignCostRows (x : ForeignPensionCost) : List Finding :=
  let contribution := excludedForeignPay x
  let results := excludedForeignEarnings x
  [amountIf x.usAtDistribution (netForeignInvestment x),
   amountIf contribution x.contribution,
   instructionIf contribution "Include employer and employee contributions for compensation.",
   instructionIf x.nonresidentWhenWorking "Apply the law when the services were performed.",
   instructionIf x.foreignSource "Require compensation from foreign sources.",
   instructionIf x.untaxedButTaxableInCash "Require exemption everywhere and taxation upon equivalent direct cash pay.",
   amountIf results x.earnings,
   instructionIf results "Trace earnings to contributions for any employee services.",
   instructionIf x.nonresidentAtAccrual "Test alien residence at payment or accrual.",
   instructionIf x.earningsUntaxedEverywhere "Require absence of domestic and foreign tax on the earnings.",
   instructionIf true "Apply Treasury's foreign tax deeming regulations.",
   instructionIf true "Apply section 1021 to basis adjustment on sales of annuity contracts."]
end TaxLaw.CorporateEarningsLaw
