import TaxLaw.ClubAndDeferral
import TaxLaw.ReceiptsAndAccounting
import TaxLaw.InterestBeforeCapitalization

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive ExcludedItem263 where
  | ordinary | nonbusiness | research174 | minesAndWell | longContract | amortized59e | expensedPlant
  deriving Repr, BEq, ToJson, FromJson

inductive ProducedAsset263 where
  | general | media | animal | edibleCrop | citrus | almond | ornamental | forest | landUnderForest
  | nurseryOrSod | beer | wine | potableSpirits | writer | photographer | artist
  deriving Repr, BEq, ToJson, FromJson

structure Capital263A where
  incurred : California.Date
  production : Overhead.Production
  inventory : Bool
  category : ProducedAsset263
  exclusion : ExcludedItem263 := .ordinary
  producedUnderContractForTaxpayer : Bool := false
  otherwiseDisallowedInDirect : Nat := 0
  ageOfSeveredEvergreenOverSix : Bool := false
  farming : Bool := false
  mandatory447OrShelter : Bool := false
  plantingYear : Nat := 0
  multipleYields : Bool := false
  preproductiveMonths : Nat := 0
  nationwideMonths : Option Nat := none
  farmingUseCountsAsDisposal : Bool := false
  casualtyFoodSameCropAndAcreageUS : Bool := false
  incurredByOriginalGrower : Bool := false
  minimumOriginalInterestBP : Nat := 0
  holdsRemainingAndParticipates : Bool := false
  holdsRemainingInterest : Bool := false
  purchasedAllOriginalLandAndReplantedThere : Bool := false
  validElectionD3 : Bool := false
  otherElectorFamily : Bool := false
  familyCorporateBP : Nat := 0
  parentSubsidiaryControlled : Bool := false
  familyPartnershipBP : Nat := 0
  relatedElection : Bool := false
  predominantlyFarming : Bool := false
  realProperty : Bool := false
  classLifeMonths : Nat := 0
  monthsToReadiness : Nat := 0
  mandatoryAgingMonths : Nat := 0
  directDebtInterest : Nat := 0
  avoidableOtherInterest : Nat := 0
  residenceInterestInTotal : Nat := 0
  flowThrough : Bool := false
  intermediatePropertyInterest : Nat := 0
  nonemployeeIndividual : Bool := false
  creatorAndFamilyOwnSubstantiallyAll : Bool := false
  creatorPrincipallyPerformsRelatedServices : Bool := false
  otherwiseDeductibleCreative : Bool := false
  excludedReproductionCosts : Bool := false
  originality : Bool := false
  aestheticDominance : Bool := false
  singleTradeTest : Bool := false
  methodChange : Bool := false
  deriving Repr, ToJson, FromJson

namespace Capital263A
def forest (x : Capital263A) :=
  x.category== .forest || x.category== .landUnderForest || (x.category== .ornamental && x.ageOfSeveredEvergreenOverSix)
def orchard (x : Capital263A) := x.category== .citrus || x.category== .almond
def food (x : Capital263A) := x.orchard || x.category== .edibleCrop
def plant (x : Capital263A) :=
  x.food || x.category== .nurseryOrSod || (x.category== .ornamental && !x.forest)
def growingTime (x : Capital263A) := x.nationwideMonths.getD x.preproductiveMonths
def routine (x : Capital263A) :=
  x.farming && !x.mandatory447OrShelter && (x.category== .animal || (x.plant && x.growingTime≤24))

def newGrower (x : Capital263A) := x.minimumOriginalInterestBP>5000 && x.holdsRemainingAndParticipates
def citrusReplant (x : Capital263A) :=
  x.category== .citrus && x.incurred.stamp≤20271222 &&
   ((x.minimumOriginalInterestBP≥5000 && x.holdsRemainingInterest) || x.purchasedAllOriginalLandAndReplantedThere)
def replant (x : Capital263A) :=
  x.food && x.casualtyFoodSameCropAndAcreageUS && (x.incurredByOriginalGrower || x.newGrower || x.citrusReplant)

def election (x : Capital263A) := x.farming && x.validElectionD3 && !x.mandatory447OrShelter
def youngGrove (x : Capital263A) := x.orchard && x.incurred.year<x.plantingYear+4
def related (x : Capital263A) :=
  x.otherElectorFamily || x.familyCorporateBP≥5000 || x.parentSubsidiaryControlled || x.familyPartnershipBP≥5000

def personalWork (x : Capital263A) :=
  x.category== .writer || x.category== .photographer || x.category== .artist
def creatorCompany (x : Capital263A) :=
  x.creatorAndFamilyOwnSubstantiallyAll && x.creatorPrincipallyPerformsRelatedServices
def creative (x : Capital263A) :=
  x.personalWork && (x.nonemployeeIndividual || x.creatorCompany) &&
   x.otherwiseDeductibleCreative && !x.excludedReproductionCosts

def aged (x : Capital263A) := x.category== .beer || x.category== .wine || x.category== .potableSpirits
def ledger (x : Capital263A) : Overhead.Production :=
  {x.production with
    producedRealOrTangiblePersonal:=x.production.producedRealOrTangiblePersonal ||
       x.producedUnderContractForTaxpayer || x.category== .media
    directCost:=x.production.directCost-x.otherwiseDisallowedInDirect
    longLife:=x.realProperty || x.classLifeMonths≥240
    productionMonthsExcludingExceptedAging:=x.monthsToReadiness-(if x.aged then x.mandatoryAgingMonths else 0)
    productionInterestAfterAllocation:=x.directDebtInterest+x.avoidableOtherInterest+
        x.intermediatePropertyInterest-x.residenceInterestInTotal}

def valid (x : Capital263A) :=
  x.incurred.valid && (x.incurred.year==2025 || x.incurred.year==2026) &&
    AnnualTaxLaw.receiptsValid x.production.prior

def small (x : Capital263A) :=
  let r := x.production.prior
  !x.production.shelter && (r.map Interest.annual).sum ≤ receiptsCap448 x.incurred.year*27720*r.length

def beforeElection (x : Capital263A) :=
  Overhead.covered x.ledger && !x.small && x.exclusion== .ordinary &&
    !x.production.specialStatutoryExceptionApplies && !x.forest && !x.routine && !x.replant && !x.creative

def electOut (x : Capital263A) :=
  x.election && x.production.producedRealOrTangiblePersonal && !x.youngGrove

def costs (x : Capital263A) :=
  if !x.valid then none
  else some (if x.beforeElection && !x.electOut then Overhead.cost x.ledger else 0)

def lines (x : Capital263A) : List EstimateLine :=
  let q := x.ledger
  let applies := x.valid && x.beforeElection && !x.electOut
  let v := x.costs
  let cost := v.getD 0
  let inter := applies && Overhead.interest q
  let kind := fun k => metTest (x.category==k)
  let ex := fun k => metTest (x.exclusion==k)
  let t := metTest
  let rep := x.replant && !x.incurredByOriginalGrower
  let opt := x.valid && x.beforeElection && x.electOut
  let amount := baseLine (opt && x.plant) (Overhead.cost q)
  let months := q.productionMonthsExcludingExceptedAging
  let n := numbers x.plant x.growingTime
  let producer := q.producedRealOrTangiblePersonal
  let money := baseLine inter
  let election := x.election || (x.related && x.relatedElection)
  [knownDollars v ++ missingEstimate (!x.valid) "Check accounting years and receipts.",
   baseLine (applies && x.inventory) cost,baseLine (applies && !x.inventory) cost,
   baseLine applies cost,baseLine applies q.directCost,baseLine applies q.allocableIndirectNoninterest,
   baseLine x.valid x.otherwiseDisallowedInDirect,t (Overhead.covered q),t producer,
   t q.acquiredInventoryPropertyForResale,kind .media,ex .nonbusiness,ex .research174,
   ex .minesAndWell,ex .longContract,t x.forest,t (x.forest && x.category != .landUnderForest),
   kind .landUnderForest,ex .amortized59e,ex .expensedPlant,
   t x.routine,kind .animal,t (x.plant && x.growingTime≤24),t x.mandatory447OrShelter,
   t x.replant,t (rep && x.newGrower),t (x.minimumOriginalInterestBP>5000),
   t x.holdsRemainingAndParticipates,t x.holdsRemainingAndParticipates,t (rep && x.citrusReplant),
   t (x.minimumOriginalInterestBP≥5000 && x.holdsRemainingInterest),
   t x.purchasedAllOriginalLandAndReplantedThere,t (x.incurred.stamp>20271222),
   t x.electOut,t x.mandatory447OrShelter,t x.youngGrove,taxLine x.election "Continue unless consent granted.",
   t (opt && x.plant),taxLine (opt && x.plant) "Treat as §1245 property.",amount,amount,
   taxLine (election && x.predominantlyFarming) "Use ADS for service-year property.",t x.related,
   t x.otherElectorFamily,t (x.familyCorporateBP≥5000),t x.parentSubsidiaryControlled,
   t (x.familyPartnershipBP≥5000),taxLine x.related "Spouse and children under 18 at year end.",
   n,numbers (x.plant && x.multipleYields) x.growingTime,numbers (x.plant && !x.multipleYields) x.growingTime,
   t x.farmingUseCountsAsDisposal,numbers x.nationwideMonths.isSome x.growingTime,t x.farming,t x.farming,
   t x.plant,kind .nurseryOrSod,t (x.food || (x.category== .ornamental && !x.forest)),
   t x.ageOfSeveredEvergreenOverSix,taxLine x.plant "Use prescribed preproductive period.",
   money q.productionInterestAfterAllocation,money q.productionInterestAfterAllocation,t inter,
   t q.longLife,t (months>24),t (months>12 && q.productionEstimatedCost>1000000),
   money q.productionInterestAfterAllocation,money x.directDebtInterest,money x.avoidableOtherInterest,
   baseLine applies x.residenceInterestInTotal,taxLine (inter && x.flowThrough) "Entity first, then beneficiary.",
   money x.intermediatePropertyInterest,numbers x.aged x.mandatoryAgingMonths,kind .beer,kind .wine,
   kind .potableSpirits,t inter,t q.longLife,t x.realProperty,t (x.classLifeMonths≥240),
   numbers producer months,taxLine producer "Begin at production.",numbers producer x.monthsToReadiness,
   baseLine applies (q.directCost+q.allocableIndirectNoninterest),t producer,t producer,
   t x.producedUnderContractForTaxpayer,t x.creative,t x.creative,t (x.personalWork && x.nonemployeeIndividual),
   t x.otherwiseDeductibleCreative,t x.excludedReproductionCosts,t x.personalWork,kind .writer,kind .photographer,
   kind .artist,t (x.category== .artist),t x.originality,t x.aestheticDominance,t x.creatorCompany,
   t x.creatorAndFamilyOwnSubstantiallyAll,t x.creatorPrincipallyPerformsRelatedServices,
   t (x.creatorCompany && x.creative),t (x.creatorCompany && x.personalWork),
   baseLine (x.valid && x.small) (receiptsCap448 x.incurred.year),t x.singleTradeTest,
   taxLine (x.small && x.methodChange) "Taxpayer change with consent under §481.",
   t applies,taxLine applies "Apply anti-avoidance rules.",taxLine applies "Apply authorized simplified methods."]
end Capital263A

def oneFactory (y : Nat) : Capital263A :=
  {incurred:=⟨y,1,1⟩,production:=AnnualTaxLaw.plantCost 1,inventory:=false,category:= .general,
   monthsToReadiness:=13,directDebtInterest:=12500}

theorem receipts_move_capitalization :
    (oneFactory 2025).costs=some 262500 ∧ (oneFactory 2026).costs=some 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
