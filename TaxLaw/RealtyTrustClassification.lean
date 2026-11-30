import TaxLaw.CaliforniaFundBase

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Funds California

/-- Four-quarter year. Amounts are after income classification, timing,
    valuation, identification and attribution. Prior spin field concerns
    only a covered distribution followed by a new REIT election. -/
structure RealtyStatus where
  trust : Funds.Trust
  repairs : List Repair := []
  quarter : Nat := 1
  yearBegins : Date := ⟨2025,1,1⟩
  distributionBeforeElection : Option Date := none
  remicRealEstateBP : Nat := 0
  timberPropertyBP : Nat := 0
  mixedSalePersonal : Nat := 0
  mixedSaleTotal : Nat := 0
  contemporaneousLeaseAssets : Bool := false
  mortgagePersonal : Nat := 0
  mortgageTotal : Nat := 0
  deriving Repr, ToJson, FromJson

def mixedAssetTest (personal total : Nat) := total > 0 && 20*personal <= 3*total

def spinDelay (x : RealtyStatus) :=
  x.distributionBeforeElection.any (fun d => x.yearBegins.stamp < (ISO.afterMonths d 120).stamp)

def noAssetRelief : Repair := ⟨false,false,none,false,0,false,0⟩
def allTrustQuarters (x : RealtyStatus) :=
  x.trust.quarters.zip (if x.repairs.isEmpty then List.replicate 4 noAssetRelief else x.repairs)

def trustQuarterRoute (yr : Nat) (q : Investments) (repair : Repair) :=
  let wide := generalQuarter yr q
  let pass := wide && specificQuarter q
  let minor := wide && repair.failingAssets > 0
  Funds.resolution pass minor q.total repair

def reitAssetLevies (x : RealtyStatus) :=
  ((allTrustQuarters x).map fun (q,c) =>
    assetLevy false (trustQuarterRoute x.yearBegins.year q c) c.netIncomeDuringFailure).sum

def reitStatus (x : RealtyStatus) :=
  let t := x.trust
  let yr := x.yearBegins.year
  x.yearBegins.valid && (yr == 2025 || yr == 2026) && plausible t &&
    x.distributionBeforeElection.all (·.valid) && !spinDelay x &&
    t.managedSharesDomesticNotFinancialAllYearElection && reelect yr t.terminatedYear t.reelectionException &&
    sufficientlyHeld t.owners && (discrepancy t.income == 0 || t.income.scheduleAndReasonableCause) &&
    (x.repairs.isEmpty || x.repairs.length == 4) &&
    (allTrustQuarters x).all (fun (q,c) => c.failingAssets <= q.total && trustQuarterRoute yr q c != .failed)

def realtyEligibility (x : RealtyStatus) : List Finding :=
  let rule := instructionIf true
  let t := x.trust
  let z := t.income
  let p := (allTrustQuarters x)[x.quarter-1]?
  let (q,repair) := p.getD (assetsOwned 0,noAssetRelief)
  let s := trustQuarterRoute x.yearBegins.year q repair
  let ok := p.isSome && x.quarter > 0 && quarterValid q
  let relief := ok && s == .reliefTax
  [instructionIf (reitStatus x) "Qualifying REIT.",
   instructionIf t.managedSharesDomesticNotFinancialAllYearElection "Management by trustees or directors.",
   instructionIf t.managedSharesDomesticNotFinancialAllYearElection "Transferable beneficial interests.",
   instructionIf t.managedSharesDomesticNotFinancialAllYearElection "Domestic corporate taxation absent part II.",
   instructionIf t.managedSharesDomesticNotFinancialAllYearElection "Neither specified financial institution nor insurer.",
   countIf true t.owners.daysWith100Owners,
   instructionIf (sufficientlyHeld t.owners) "Satisfies ownership tests.",
   instructionIf (reitStatus x) "Asset and income conditions met.",
   rule "Maintain first four conditions throughout year and at least 335 days with 100 owners, proportionately for short year.",
   rule "Mandatory company tests.",
   instructionIf t.managedSharesDomesticNotFinancialAllYearElection "Current or continuing election.",
   ratioIf true z.broad95 z.adjustedGross ++ instructionIf true "Require at least 95 percent excluding prohibited income.",
   rule "Dividends.",
   rule "Interest.",
   rule "Qualified real property rents.",
   rule "Noninventory stock, securities and real estate disposition gains.",
   rule "Real property tax reductions and refunds.",
   rule "Foreclosure income and gains.",
   rule "Non-profit-dependent mortgage, purchase or lease commitments.",
   rule "§857(b)(6) protected dispositions.",
   rule "Historical timber mineral royalty rule expired.",
   ratioIf true z.realEstate75 z.adjustedGross ++ instructionIf true "Require 75 percent excluding prohibited income.",
   rule "Qualified rents.",
   rule "Realty-mortgage interest.",
   rule "Qualifying noninventory realty gains.",
   rule "Distributions and gains from qualifying REIT equity.",
   rule "Realty tax abatements and refunds.",
   rule "Foreclosure income and gains.",
   rule "Qualifying commitments.",
   rule "Protected sale except nonqualified public REIT debt.",
   rule "Temporary qualifying investment income.",
   countIf ok x.quarter,
   ratioIf ok q.propertyCashAndGovernment q.total,
   ratioIf ok q.otherSecurities q.total,
   ratioIf ok q.subsidiaries q.total ++ ratioIf true (limitTRS x.yearBegins.year) 100,
   ratioIf ok q.nonqualifiedPublicDebt q.total,
   instructionIf ok "For issuers outside qualified assets and taxable subsidiaries.",
   ratioIf ok q.maxIssuer q.total,
   ratioIf ok q.maxVoteBP 10000,
   ratioIf ok q.maxIssueValueBP 10000,
   instructionIf (ok && (s == .fluctuations || s == .within30)) "Preserve market drift or timely acquisition cure.",
   rule "Special definitions.",
   rule "Use market quote or good-faith value subject to REIT upper bound.",
   rule "Real estate, mortgages, REIT shares, public REIT debt and one-year investment of new capital.",
   rule "Include ownership, leaseholds and options but exclude mineral, oil and gas royalties.",
   rule "Temporary income.",
   rule "Stock or debt.",
   rule "Temporary investment.",
   rule "Within one year from receipt of new capital.",
   rule "New capital.",
   rule "Equity except dividend reinvestment plans.",
   rule "Public debt maturing in five years or more.",
   ratioIf true (if x.remicRealEstateBP >= 9500 then 10000 else x.remicRealEstateBP) 10000 ++ instructionIf true "Treat REMIC as realty and mortgage interest at 95 percent, else look through, combine tiers.",
   rule "1940 Act definitions.",
   rule "Hedges subject to regulatory rules.",
   rule "Omit properly identified realty debt risk hedges.",
   rule "Omit qualifying currency-risk hedges including termination.",
   rule "Linked termination hedges.",
   rule "Original qualifying hedge.",
   rule "Debt extinguished or related property disposed.",
   rule "Related offsetting hedge.",
   rule "Exclude resulting hedge amounts to extent qualifying.",
   rule "Require §1221(a)(7) identification including cure.",
   rule "Historical timber rule.",
   rule "§631(a) election.",
   rule "§631(b) gain.",
   rule "One-year requirement waived historically.",
   rule "Deem timber sold to taxable subsidiary under historical rule.",
   rule "Noninventory treatment.",
   rule "Unavailable after sunset.",
   instructionIf (x.timberPropertyBP > 5000) "Timber REIT exceeds fifty percent value.",
   rule "Secretary may classify.",
   rule "Exclude otherwise unqualified item.",
   rule "Treat otherwise nonqualifying income as qualifying.",
   rule "Functional foreign currency as cash.",
   rule "For normal qualifying operations or relevant asset acquisition and holding.",
   rule "Exclude securities dealing or substantial trading.",
   rule "Public REIT under §562(c)(2).",
   rule "Public REIT debt solely qualified by statutory addition.",
   instructionIf (discrepancy z > 0 && z.scheduleAndReasonableCause) "Income tests preserved with §857(b)(5) tax.",
   rule "Schedule each income item.",
   rule "Reasonable cause without willful neglect.",
   instructionIf relief "Preserve asset test by general cure.",
   rule "Schedule failing assets.",
   rule "Reasonable cause without willful neglect.",
   rule "Dispose within six months after identification quarter or prescribed period.",
   rule "Or otherwise satisfy within period.",
   instructionIf (ok && s == .minor) "Limited to paragraph (4)(B)(iv).",
   amountIf ok (min (q.total/100) 10000000),
   amountIf ok (q.total/100),
   amountIf ok 10000000,
   rule "Timely disposition after identification.",
   rule "Or cure requirements in prescribed time.",
   amountIf relief (assetLevy false s repair.netIncomeDuringFailure),
   amountIf relief 50000,
   amountIf relief (regular false repair.netIncomeDuringFailure),
   rule "Period begins upon failure and ends earlier of disposal or first compliant quarter-end.",
   rule "Treat as excise tax with deficiency procedures.",
   instructionIf (spinDelay x) "Bar election within ten years of covered §355 or §356 distribution including successors. Account for §355(h)(2)(A) exception.",
   rule "Treat qualifying incidental leased personal property as realty.",
   rule "Disposition conditions.",
   rule "Leased with realty.",
   rule "Personal and related realty contemporaneously disposed.",
   ratioIf (x.mixedSaleTotal > 0) x.mixedSalePersonal x.mixedSaleTotal,
   instructionIf (x.contemporaneousLeaseAssets && mixedAssetTest x.mixedSalePersonal x.mixedSaleTotal) "Protected gains as realty disposition.",
   instructionIf (mixedAssetTest x.mortgagePersonal x.mortgageTotal) "Personal collateral at most 15 percent by value.",
   rule "Qualifying mortgage interest.",
   rule "Qualifying mortgage asset.",
   rule "Qualifying disposition.",
   rule "Use mortgage interest apportionment valuation principles.",
   rule "Value collateral for gain upon disposition.",
   rule "Historical timber termination year ends under enactment rule."]

def increasedSubsidiaryAssets (yr : Nat) : RealtyStatus :=
  { trust := (soldHouse 7 2500000).testsBeforeSale, yearBegins := ⟨yr,1,1⟩ }

theorem larger_subsidiary_percentage_begins_after_2025 :
    reitStatus (increasedSubsidiaryAssets 2025) = false ∧
    reitStatus (increasedSubsidiaryAssets 2026) = true := by decide +kernel

theorem general_asset_failure_is_ineligible_for_minor_cure :
    let repaired : Repair := ⟨false,true,some 31,true,200,true,100000⟩
    trustQuarterRoute 2025 (assetsOwned 2000001) repaired = .reliefTax ∧
    trustQuarterRoute 2025 {assetsOwned 0 with maxVoteBP := 1001} repaired = .minor := by decide +kernel
end TaxLaw.CorporateEarningsLaw
