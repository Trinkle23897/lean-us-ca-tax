import TaxLaw.ForeignCreditCeiling

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open International (CreditCategory)

inductive BasketIncome where
  | defaultGeneral | personalHolding | currentQEF | disc | formerFSC | nonUSIncomeTaxBase
  | activeBank | insuranceReserves | insuranceRisk
  | subpartFWithGrossUp | cfcInterestRentOrRoyalty | cfcDividendOrInvestment | cfcQEF
  | tenPctDividend | tenPctQEF
  deriving Repr, DecidableEq, ToJson, FromJson
structure CategoryAmount where
  kind : BasketIncome
  gross : Nat
  foreignBranch : Bool := false
  testedInclusion : Bool := false
  exportedUSPropertyFinancing : Bool := false
  appraisedImportContentBP : Nat := 0
  factored864 : Bool := false
  financialGroup : Bool := false
  individuallyFinancial : Bool := false
  passiveShareOfEarningsOrAllocation : Markets.Fraction := ⟨0,1⟩
  deMinimis954ForThisSource : Bool := false
  substantiatedDividendCategory : Bool := true
  taxOnPotentialPassive : Nat := 0
  deemedOnPotentialPassive : Nat := 0
  netPotentialPassiveIncluding78 : Nat := 0
  corporation : Bool := true
  treatyResourced : Bool := false
  separate865or904h : Bool := false
  characterAllocationVerified : Bool
  deriving Repr, ToJson, FromJson
def cfcCategory (t : BasketIncome) :=
  t matches .subpartFWithGrossUp | .cfcInterestRentOrRoyalty | .cfcDividendOrInvestment | .cfcQEF
def tenPercentPayor (t : BasketIncome) := t == .tenPctDividend || t == .tenPctQEF
def mandatedPassive (t : BasketIncome) := t == .disc || t == .formerFSC
def highTax904 (x : CategoryAmount) :=
  decide (100*(x.taxOnPotentialPassive+x.deemedOnPotentialPassive) >
    (if x.corporation then 21 else 37)*x.netPotentialPassiveIncluding78)
def exportInterest904 (x : CategoryAmount) :=
  x.exportedUSPropertyFinancing && x.appraisedImportContentBP ≤ 5000 && !x.factored864
def presumptivePassive (x : CategoryAmount) :=
  let t := x.kind
  if mandatedPassive t then x.gross
  else if tenPercentPayor t && !x.substantiatedDividendCategory then x.gross
  else if cfcCategory t && x.deMinimis954ForThisSource && !x.factored864 then 0
  else if cfcCategory t || tenPercentPayor t then International.weight x.gross x.passiveShareOfEarningsOrAllocation
  else if (t == .personalHolding || t == .currentQEF || x.factored864) && !exportInterest904 x &&
    !(x.financialGroup || x.individuallyFinancial) then x.gross else 0
def passiveBucket (x : CategoryAmount) :=
  if !mandatedPassive x.kind && highTax904 x then 0 else presumptivePassive x
def remainingCategory (x : CategoryAmount) : CreditCategory :=
  if x.kind == .nonUSIncomeTaxBase then .general
  else if x.testedInclusion then .section951A else if x.foreignBranch then .branch else .general
def categoryReady (x : CategoryAmount) :=
  x.characterAllocationVerified && x.passiveShareOfEarningsOrAllocation.valid &&
    x.appraisedImportContentBP ≤ 10000 && !(x.testedInclusion && x.foreignBranch)

def passiveOrBusinessRows (x : CategoryAmount) : List Finding :=
  let ok := categoryReady x
  let t := x.kind
  let p := passiveBucket x
  let other := remainingCategory x
  let nonpass := x.gross-p
  let fin := x.financialGroup || x.individuallyFinancial
  let n := tenPercentPayor t
  let high := highTax904 x
  let money := fun b => amountIf (ok && b)
  let allocated := fun k => money (other == k) nonpass
  let say := fun (v : Bool) => instructionIf (ok && v)
  [say true "Separate limitations by category." ++ reviewIf (!ok) "Verify earnings classifications, group activity and high-tax grouping.",
   allocated .section951A,allocated .branch,money true p,allocated .general,say true "Classify each item separately.",
   money true p,allocated .general,money (t == .personalHolding) p,money (t == .currentQEF) p,
   money (high || exportInterest904 x) nonpass,money (exportInterest904 x) nonpass,money high nonpass,
   say x.factored864 "Apply the §864(d)(6) financing rule only for a CFC.",
   money (mandatedPassive t) p,money (t == .disc) p,money (t == .formerFSC) p,
   say (t == .formerFSC) "Use historical definitions of §§922, 923 and 927.",
   money fin nonpass,say x.financialGroup "Financial services group.",
   say x.individuallyFinancial "Predominantly active financing, banking or insurance.",
   say x.financialGroup "Apply the modified §1504 group predominance test.",
   say x.financialGroup "Include U.S. corporate members.",
   say x.financialGroup "Count CFC income with both 80% voting and value ownership.",
   say fin "Apply regulatory predominance standards.",
   money fin x.gross,money (t matches .activeBank | .insuranceReserves | .insuranceRisk) nonpass,
   money (fin && t == .personalHolding) nonpass,say fin "Apply financial services definition.",
   money (t == .activeBank) nonpass,money (t == .insuranceReserves) nonpass,money (t == .insuranceRisk) nonpass,
   say n "Noncontrolled ten-percent foreign corporation.",
   say (t == .tenPctDividend) "Specified corporation under §245A(b).",
   say (t == .tenPctQEF) "PFIC satisfying prior §902 stock test.",
   say (cfcCategory t) "Use CFC rules for CFC-period earnings.",
   say (t == .tenPctQEF) "Apply dividend look-through to §1293 amount.",
   money high (presumptivePassive x),money true x.taxOnPotentialPassive,money true x.deemedOnPotentialPassive,
   ratioIf ok (if x.corporation then 21 else 37) 100,
   say (exportInterest904 x) "Financing for foreign use or consumption.",
   say x.exportedUSPropertyFinancing "U.S. production by taxpayer or related person.",
   ratioIf (ok && x.exportedUSPropertyFinancing) x.appraisedImportContentBP 10000,
   say x.exportedUSPropertyFinancing "Use the appraised import value.",
   say (t == .nonUSIncomeTaxBase) "Tax on nonincome is a general-category tax.",
   say true "Former 2005–2006 classification election expired.",say true "Continuing election limited to those years.",
   say true "Use §954(d)(3) related persons.",allocated .branch,money x.foreignBranch p,
   say true "Preserve categories across changes.",say true "Identify post-2006 category of old taxes.",
   say true "Check prescribed allocation of historic carryback."]

def lookThrough904Rows (x : CategoryAmount) : List Finding :=
  let t := x.kind
  let ok := categoryReady x
  let p := passiveBucket x
  let cfc := ok && cfcCategory t
  let qef := ok && t == .cfcQEF
  let n := ok && tenPercentPayor t
  let r := x.passiveShareOfEarningsOrAllocation
  let treaty := ok && x.treatyResourced
  let say := instructionIf ok
  [instructionIf cfc "Look through to attributable passive income.",
   amountIf (ok && t == .subpartFWithGrossUp) p,amountIf (ok && t == .cfcInterestRentOrRoyalty) p,
   amountIf (ok && t == .cfcDividendOrInvestment) p,amountIf cfc r.owned,amountIf cfc r.total,
   amountIf (cfc && x.deMinimis954ForThisSource && !x.factored864) 0,
   instructionIf cfc "Ignore high-tax reclassification at CFC level.",
   amountIf cfc (presumptivePassive x) ++ amountIf cfc p,
   instructionIf cfc "Treat §951(a)(1)(B) as dividends and attributable §78 gross-ups as §951(a)(1)(A).",
   instructionIf qef "Apply CFC inclusion rules to QEF.",
   instructionIf qef "Both CFC and PFIC.",instructionIf qef "U.S. shareholder.",amountIf qef p,
   amountIf n p,amountIf n r.owned,amountIf n r.total,
   instructionIf cfc "Trace lower-tier noncontrolled dividend pools.",
   instructionIf n "Apply separate-category dividend rules.",instructionIf n "Use §316 earnings.",
   instructionIf n "Use prescribed preacquisition E&P rules.",
   amountIf (n && !x.substantiatedDividendCategory) x.gross,
   instructionIf n "Apply high-tax rules after look-through.",
   instructionIf n "Apply prescribed allocation to any historical carry.",
   say "Use statutory CFC and owner definitions.",say "Apply §957.",say "Apply §951(b).",
   instructionIf treaty "Treaty source election.",
   instructionIf treaty "Otherwise U.S.-source.",instructionIf treaty "Foreign-source under treaty.",
   instructionIf treaty "Treaty benefit chosen.",
   amountIf (treaty && !x.separate865or904h) x.gross,
   instructionIf (treaty && x.separate865or904h) "Apply the separate §865(h) or §904(h)(10) rule.",
   instructionIf treaty "Follow separate treaty guidance.",say "Apply implementing regulations.",
   say "Coordinate related-party look-through and separate loss rules.",
   say "Prevent character manipulation.",say "Apply prescribed further look-through.",
   say "Subsection (e) repealed."]

def cfcEarningsPool (tax : Nat) : CategoryAmount :=
  {kind := .cfcDividendOrInvestment,gross := 180000,passiveShareOfEarningsOrAllocation := ⟨60000,180000⟩,
   taxOnPotentialPassive := tax,netPotentialPassiveIncluding78 := 60000,characterAllocationVerified := true}
theorem high_tax_after_lookthrough :
    passiveBucket (cfcEarningsPool 12600) = 60000 ∧ passiveBucket (cfcEarningsPool 12601) = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
