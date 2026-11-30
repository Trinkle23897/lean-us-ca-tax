import TaxLaw.DomesticExports
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Markets (Fraction)
open California (Date)
structure FilmEstimates where
  financingSameFilmAndDISCFilmActivity : Bool
  usBorrowerPartnersOrOfficersAndDirectors : Bool
  activeMaker : Bool
  requiredStudioDomestic : Bool
  photographedAbroad : Fraction
  servicesUSOrFullyTaxable : Nat
  servicesAll : Nat
  contingentAndFullyTaxed : Nat
  reasonableCosts : Nat
  comparableReceipts : Fraction
  permittedRegulatoryMethod : Bool
  deriving Repr, ToJson, FromJson
def domesticFilmMaker (p : FilmEstimates) :=
  p.usBorrowerPartnersOrOfficersAndDirectors && p.activeMaker && p.requiredStudioDomestic &&
  p.photographedAbroad.valid && 5*p.photographedAbroad.owned ≤ p.photographedAbroad.total &&
  p.contingentAndFullyTaxed ≤ p.servicesUSOrFullyTaxable && p.servicesUSOrFullyTaxable ≤ p.servicesAll &&
  5*(p.servicesUSOrFullyTaxable-p.contingentAndFullyTaxed) ≥ 4*(p.servicesAll-p.contingentAndFullyTaxed)
def filmAlternative (f : FilmEstimates) :=
  f.permittedRegulatoryMethod && f.financingSameFilmAndDISCFilmActivity && domesticFilmMaker f &&
    f.comparableReceipts.valid
structure ProducerLoan where
  principal : Nat
  made : Date
  noteMaturity : Option Date
  designatedAtIssue : Bool
  eligibleUSProducer : Bool
  openingAccumulated : Nat
  allLenderPriorUnpaid : Nat
  yearEndPresumption : Bool
  allBorrowerPriorUnpaid : Nat
  sameYearPriorCounted : Nat
  openingPlant : Nat
  openingInventory : Nat
  closingEligibleBasis : Nat
  previousDomesticResearch : Nat
  currentDomesticResearch : Nat
  threeYearExportShare : Fraction
  film : Option FilmEstimates
  borrowerAggregationAndSection174EligibilityChecked : Bool
  deriving Repr, ToJson, FromJson
def noteWithinFive (p : ProducerLoan) :=
  p.noteMaturity.any (fun d => d.valid && p.made.stamp ≤ d.stamp && d.stamp ≤ (Procedure.months p.made 60).stamp)
def producerTerms (p : ProducerLoan) :=
  p.borrowerAggregationAndSection174EligibilityChecked && p.made.valid && p.threeYearExportShare.valid &&
   p.film.all filmAlternative
def lenderLimit (p : ProducerLoan) :=
  if p.yearEndPresumption then p.principal else p.openingAccumulated-p.allLenderPriorUnpaid
def priorProduction (p : ProducerLoan) := p.openingPlant+p.openingInventory
def projectedAssets (p : ProducerLoan) :=
  priorProduction p+p.previousDomesticResearch+(p.film.map (·.reasonableCosts)).getD 0
def producersFraction (p : ProducerLoan) := (p.film.map (·.comparableReceipts)).getD p.threeYearExportShare
def financingLimit (p : ProducerLoan) :=
  let share := producersFraction p
  DRD.ratio share.owned share.total (projectedAssets p)-p.allBorrowerPriorUnpaid
def annualInvestmentLimit (p : ProducerLoan) :=
  (p.closingEligibleBasis-priorProduction p)+p.currentDomesticResearch-p.sameYearPriorCounted
def qualifyingLoan (p : ProducerLoan) :=
  if producerTerms p && p.eligibleUSProducer && p.designatedAtIssue && noteWithinFive p then
    min (min p.principal (lenderLimit p)) (min (financingLimit p) (annualInvestmentLimit p)) else 0
def loanExportRows (p : ProducerLoan) (use : Bool) : List Finding :=
  let ok := use && producerTerms p
  let n := amountIf ok
  let q := producersFraction p
  let chosen := p.film.any filmAlternative
  let f := p.film
  let film := fun g => optionalAmount (f.map g)
  let yes := fun b => instructionIf (ok && b)
  [n (qualifyingLoan p) ++ reviewIf (use && !producerTerms p) "Check authority for domestic research, producer groups and any film method.",
   n (lenderLimit p),dateIf (ok && noteWithinFive p) (p.noteMaturity.getD p.made),
   yes p.eligibleUSProducer "U.S. manufacturer, grower, producer or extractor ignoring (c)(2)(C),(D).",
   yes p.designatedAtIssue "Designated at issue.",n (financingLimit p),
   n p.openingPlant,n p.openingInventory,n p.previousDomesticResearch,ratioIf ok q.owned q.total,
   n (annualInvestmentLimit p),n (p.closingEligibleBasis-priorProduction p),n p.currentDomesticResearch,
   yes chosen "Permitted film method.",amountIf (ok && chosen) (projectedAssets p),
   ratioIf (ok && chosen) q.owned q.total,
   yes (f.any domesticFilmMaker) "Domestic film maker.",
   yes (f.any (·.usBorrowerPartnersOrOfficersAndDirectors)) "U.S. borrower and required partners, officers or directors.",
   yes (f.any (·.activeMaker)) "Making the financed film.",yes (f.any (·.requiredStudioDomestic)) "Studios in United States.",
   ratioIf chosen ((f.map (·.photographedAbroad.owned)).getD 0) ((f.map (·.photographedAbroad.total)).getD 0),
   film (fun a => a.servicesUSOrFullyTaxable-a.contingentAndFullyTaxed),
   film (fun a => a.servicesAll-a.contingentAndFullyTaxed),film FilmEstimates.contingentAndFullyTaxed,
   yes chosen "Require full gross-income inclusion for fully taxable compensation."]
def plantExpansion (year : Nat) : ProducerLoan :=
  ⟨40000,⟨2025,4,8⟩,some ⟨year,4,8⟩,true,true,100000,70000,false,5000,0,
    110000,30000,165000,0,0,⟨1,4⟩,none,true⟩
theorem three_producer_limits :
    qualifyingLoan (plantExpansion 2030) = 25000 ∧
    qualifyingLoan {plantExpansion 2030 with allLenderPriorUnpaid := 87000} = 13000 ∧
    qualifyingLoan {plantExpansion 2030 with threeYearExportShare := ⟨1,10⟩} = 9000 ∧
    qualifyingLoan {plantExpansion 2030 with noteMaturity := some ⟨2030,4,9⟩} = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
