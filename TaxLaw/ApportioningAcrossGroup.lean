import TaxLaw.ConnectionAtExit

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

structure ForeignReceivable where
  otherwiseNoninterestIncome : Nat
  acquiredFromRelated : Bool
  inventory : Bool
  related267 : Bool
  related951or954 : Bool
  cfcCustomerLoan : Bool
  sameForeignCountryAndSubstantialAssets : Bool
  noBaseIncomeIgnoringMinorAmountsAndNoECI : Bool
  deriving Repr, ToJson, FromJson
def factoringInterest (x : ForeignReceivable) :=
  (x.related267 || x.related951or954) && (x.cfcCustomerLoan || (x.acquiredFromRelated &&
    !(x.sameForeignCountryAndSubstantialAssets && x.noBaseIncomeIgnoringMinorAmountsAndNoECI)))
def receivableRows (x : ForeignReceivable) : List Finding :=
  let interest := factoringInterest x
  let claim := x.acquiredFromRelated && (x.related267 || x.related951or954)
  let loan := interest && x.cfcCustomerLoan
  let tell := instructionIf interest
  let value := amountIf interest x.otherwiseNoninterestIncome
  [value,tell "Treat as interest on a loan to the obligor.",tell "Apply §904.",tell "Apply subpart F.",
   instructionIf claim "Related party trade or service receivable.",
   instructionIf (claim && x.inventory) "Receivable for inventory.",
   instructionIf (claim && !x.inventory) "Receivable for services.",
   tell "Use statutory related parties.",instructionIf x.related267 "§267(b) relationship.",
   instructionIf x.related951or954 "§951(b) shareholder or §954(d)(3) related person.",
   tell "Specified exclusions do not apply.",tell "Exclude §904 export financing relief.",
   tell "Exclude §954(b)(3)(A) de minimis rule.",tell "Exclude §954(c)(2)(B) financing.",
   tell "Exclude §954(c)(3)(A)(i) related payments.",
   instructionIf loan "CFC financing loan.",
   instructionIf (loan && x.inventory) "Finances related inventory.",
   instructionIf (loan && !x.inventory) "Finances a related service.",
   amountIf loan x.otherwiseNoninterestIncome,
   instructionIf (claim && !interest) "Same-country receivable exception.",
   instructionIf (claim && x.sameForeignCountryAndSubstantialAssets) "Both organized there and substantial assets there.",
   instructionIf (claim && x.noBaseIncomeIgnoringMinorAmountsAndNoECI) "No ECI or base income absent transfer, ignoring de minimis.",
   tell "Apply anti-avoidance regulations."]

structure GroupAssetInterest where
  adjustedBasis : Nat
  attributableEP : Int
  epiAlreadyInBasis : Nat
  lowerTierEPAfterDuplicateAdjustments : Int
  lowerTierVoteIncludingConstructiveBP : Nat
  primaryVoteBP : Nat
  primaryValueBP : Nat
  member1504 : Bool
  foreignStockIssuer : Bool
  eciGrossBP : Nat
  exemptPortionAfterEP : Nat
  includedStockAssignedForeign : Bool
  bank581or591 : Bool
  unrelatedMajority : Bool
  separateByLaw : Bool
  regulatedHoldingCompany : Bool
  regulatedActiveBankSubsidiary : Bool
  netDomesticAssetsExceptThisStock : Nat
  netForeignAssetsExceptThisStock : Nat
  groupApportionableInterest : Nat
  allSpecialGroupAndBasisAdjustmentsVerified : Bool
  deriving Repr, ToJson, FromJson
def member864 (x : GroupAssetInterest) :=
  x.member1504 || (x.foreignStockIssuer && x.eciGrossBP > 5000 && max x.primaryVoteBP x.primaryValueBP ≥ 8000)
def stockAdjustment864 (x : GroupAssetInterest) : Int :=
  if member864 x || x.primaryVoteBP < 1000 then 0 else
  x.attributableEP - x.epiAlreadyInBasis +
    (if x.lowerTierVoteIncludingConstructiveBP ≥ 1000 then x.lowerTierEPAfterDuplicateAdjustments else 0)
def groupStockBasis (x : GroupAssetInterest) :=
  if member864 x then 0 else ((x.adjustedBasis:Int)+stockAdjustment864 x).toNat
def splitGroupInterest (x : GroupAssetInterest) : Option International.Divided := do
  let s := groupStockBasis x
  guard (x.allSpecialGroupAndBasisAdjustmentsVerified && x.exemptPortionAfterEP ≤ s &&
    [x.primaryVoteBP,x.primaryValueBP,x.eciGrossBP,x.lowerTierVoteIncludingConstructiveBP].all (· ≤ 10000))
  let stock := s-x.exemptPortionAfterEP
  let domestic := x.netDomesticAssetsExceptThisStock + (if x.includedStockAssignedForeign then 0 else stock)
  let total := x.netDomesticAssetsExceptThisStock+x.netForeignAssetsExceptThisStock+stock
  guard (total > 0)
  return International.divide x.groupApportionableInterest
    (Markets.scaled x.groupApportionableInterest domestic total)

def expense864Rows (x : GroupAssetInterest) : List Finding :=
  let r := splitGroupInterest x
  let ok := r.isSome
  let adjust := ok && !member864 x && x.primaryVoteBP ≥ 1000
  let financial := x.bank581or591 && x.unrelatedMajority && x.separateByLaw
  let relatedBank := x.regulatedHoldingCompany || x.regulatedActiveBankSubsidiary
  let pct := fun v => ratioIf ok v 10000
  let change := stockAdjustment864 x
  let say := instructionIf ok
  [amountIf ok (r.getD ⟨0,0⟩).domestic ++ amountIf ok (r.getD ⟨0,0⟩).foreign ++
     reviewIf (!ok) "Check appropriate group, direct allocations, duplicate inclusions, exempt portions and adjusted bases.",
   amountIf ok x.groupApportionableInterest,amountIf ok (groupStockBasis x),
   amountIf ok x.exemptPortionAfterEP,amountIf adjust (groupStockBasis x),
   amountIf adjust change.toNat,amountIf adjust (min x.adjustedBasis (-change).toNat),
   instructionIf adjust "Nonaffiliated 10% stock.",instructionIf (ok && !member864 x) "Outside the group.",
   pct x.primaryVoteBP,
   balanceIf (adjust && x.lowerTierVoteIncludingConstructiveBP ≥ 1000) x.lowerTierEPAfterDuplicateAdjustments,
   pct x.lowerTierVoteIncludingConstructiveBP,say "Attribute proportionately through corporations, partnerships and trusts.",
   amountIf adjust x.epiAlreadyInBasis,say "Determine the affiliated group.",
   instructionIf (ok && member864 x) "Group member.",pct x.eciGrossBP,pct (max x.primaryVoteBP x.primaryValueBP),
   instructionIf (ok && (financial || relatedBank)) "Apply separate financial group for interest only.",
   instructionIf financial "Qualifying regulated institution.",instructionIf x.bank581or591 "§581 or §591 institution.",
   instructionIf x.unrelatedMajority "Predominantly unrelated business.",
   instructionIf x.separateByLaw "Mandatorily separate operations.",
   instructionIf relatedBank "Regulated category.",instructionIf x.regulatedHoldingCompany "Bank holding company.",
   instructionIf x.regulatedActiveBankSubsidiary "Predominantly active financial subsidiary.",
   instructionIf relatedBank "Treat as qualifying financial institution to the prescribed extent.",
   say "Treat the full group as one for undirected noninterest expenses.",
   say "Apply required regulatory adjustments.",say "Check resourcing and consolidation.",
   say "Directly allocate interest on integrated financial transactions where prescribed.",
   say "Allocate across members and foreign categories.",say "Check direct allocation of §246A interest.",
   say "Check insurer exempt asset modifications.",say "Count each expense and asset once.",
   say "Check applicable exceptions.",instructionIf true "Former worldwide election repealed."]

def pooledAssetInterest : GroupAssetInterest :=
  ⟨200000,90000,30000,20000,1000,2000,2000,false,true,1000,0,true,false,false,false,false,false,
   500000,0,78000,true⟩
theorem lower_tier_basis_edge :
    splitGroupInterest pooledAssetInterest = some ⟨50000,28000⟩ ∧
    groupStockBasis {pooledAssetInterest with lowerTierVoteIncludingConstructiveBP := 999} = 260000 ∧
    groupStockBasis {pooledAssetInterest with attributableEP := -250000} = 0 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
