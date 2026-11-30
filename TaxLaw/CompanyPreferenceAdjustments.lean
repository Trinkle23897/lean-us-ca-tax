import TaxLaw.CompanyBusinessTests
import TaxLaw.PollutionAndRecapture

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open BondLaw

structure CompanyPreferenceYear where
  sale : Option ExtraGain := none
  depletion : Option Ore := none
  environmental : Option Pollution := none
  projectCost : Option ExpensePeriod := none
  exemptInterest : Option Funding := none
  deriving Repr, ToJson, FromJson

def preferenceResults (ca : Bool) (x : CompanyPreferenceYear) : List Finding :=
  let gain := x.sale.bind passGain
  let capital := shareIf gain.isSome ((gain.map (·.1)).getD 0) 5 ++
    reviewIf (x.sale.isSome && gain.isNone) "Check REIT allocations."
  let pollution := x.environmental.map pollutionSplit
  let facility := shareIf pollution.isSome ((pollution.map (·.1)).getD 0) 5
  let ore := x.depletion.map (oreReduced ca)
  let oreCost := amountIf (ore.any (!·.1)) 0 ++ shareIf (ore.any (·.1)) ((ore.map (·.2)).getD 0) 5
  let project := x.projectCost.bind (projectCosts ca)
  let p := x.projectCost.getD (costPeriod 2025 1)
  let special := project.any (·.section611BasisExclusion)
  let oil := p.category matches .oilOrGasWell ..
  let immediate := shareIf project.isSome ((project.map (·.immediate)).getD 0) 200
  let deferred := shareIf project.isSome ((project.map (·.ratableAlso1254)).getD 0) 200
  let funding := x.exemptInterest.getD portfolio
  let basis := funding.average
  let bank := x.exemptInterest.any (·.bank585WithinCorporate291)
  let rate := (x.exemptInterest.bind bankExpense).map (·.denied291)
  let bankInterest := shareIf rate.isSome ((rate.map (·.1)).getD 0) ((rate.map (·.2)).getD 1) ++
    reviewIf (bank && rate.isNone) "Verify §265 adjustments, allocated cost and average bases."
  let ins := instructionIf
  if ca then
    [ins true "Apply §291 subject to state modifications. Additional gain, depletion reduction, amortizable environmental basis and bank-interest denial follow." ++
      capital ++ oreCost ++ facility ++ bankInterest,
     ins project.isSome "Use §24423 for §263(c). Immediate and ratable deductions follow." ++ immediate ++ deferred]
  else
    [ins true "Apply corporate preference adjustments.",
   capital,
   optionalAmount (x.sale.map (·.ordinaryOnHypothetical1245)),
   optionalAmount (x.sale.map (·.ordinary1250Before291)),
   ins gain.isSome "Recognize additional ordinary gain as §1250. Omit amounts within §1250(d)." ++ capital,
   oreCost,
   optionalAmount (x.depletion.map (·.eligible613Before291)),
   optionalAmount (x.depletion.map (·.yearEndBasisBeforeDepletion)),
   bankInterest,
   facility,
   ins project.isSome "Compute corporate resource adjustment.",
   immediate,
   ins (oil && special) "Integrated producer's §263(c) costs.",
   ins (!oil && special) "Eligible §616(a) or §617(a) costs.",
   shareIf special (3*p.otherwiseEligible) 10,
   deferred ++ countIf special (activeMonths p),
   ins special "Include ratable deductions in §1254 recapture tracking.",
   ins (oil && special) "Crude oil producer excluded from §613A(c) by §613A(d)(2) or (4).",
   ins special "Exclude the basis corresponding to covered costs when computing §611 depletion.",
   ins pollution.isSome "Coordinate §169 and depreciation.",
   shareIf pollution.isSome ((pollution.map (·.2)).getD 0) 5 ++ ins pollution.isSome "Basis available under §168.",
   amountIf (x.sale.any (·.certifiedPartWith169Election)) 0,
   ins (x.sale.any (·.reit856)) "Remove qualifying capital gain dividends from the REIT excess and pass through §1250 character to applicable corporate shareholders." ++ optionalAmount (gain.map (·.2)),
   ins true "Apply the asset and bank item definitions.",
   ins bank "Financial institution preference.",
   ins true "Repealed subparagraph (A).",
   ins bank "Tax-exempt carrying interest of §585(a)(2) banks on obligations acquired after 1982 through August 7, 1986, including deemed acquisitions.",
   optionalAmount (if bank then funding.otherAllocationEstablishedUnderRules else none) ++ ratioIf (bank && funding.otherAllocationEstablishedUnderRules.isNone && basis.all291>0) (basisSplit basis).2 (50*basis.all291),
   shareIf bank (basisSplit basis).2 50,
   amountIf bank basis.all291,
   amountIf bank funding.expense.depositsCertificatesAndSharesNotCounted,
   ins bank "Apply the §265(b) cross-reference.",
   ins bank "Post-cutoff qualified issues follow §265(b)(3). Treat the limited §265(b)(7) share as acquired August 7, 1986." ++ shareIf bank (shifted basis) 50,
   ins true "Definitions in §§1245(a)(3) and 1250(c)."]

def drillingExpense : CompanyPreferenceYear :=
  {projectCost := some (costPeriod 2025 1), environmental := some ⟨true,true,24000⟩}

theorem drilling_has_distinct_state_basis :
    projectCosts true (costPeriod 2025 1) = some ⟨0,0,false⟩ ∧
    projectCosts false (costPeriod 2025 1) = some ⟨56000000,4800000,true⟩ ∧
    pollutionSplit ⟨true,true,24000⟩ = (96000,24000) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
