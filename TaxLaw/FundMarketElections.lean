import TaxLaw.FundInclusions

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TradingFund where
  | national | approved | comparableRedeemable | eligibleOption | unavailable
  deriving Repr, DecidableEq, ToJson, FromJson

structure MarkedElection where
  place : TradingFund
  ric : Bool := false
  redeemableOrPublishesNAV : Bool := false
  ownerUSorCFC : Bool
  ownerCFC : Bool := false
  testedPfic : Bool
  effective : Bool
  consentRevoked : Bool := false
  firstAfterStart : Bool := false
  qualifiedEntirePeriod : Bool := false
  precedingRICMark : Bool := false
  firstRICInterestCents : Nat := 0
  openingForSale : Nat
  openingCalifornia : Nat
  immigrationSpread : Nat := 0
  firstUSYearJanuaryValue : Option Nat := none
  inherited1014WithElection : Option Nat := none
  priorInclusions : Nat := 0
  priorDeductions : Nat := 0
  priorFirstYear1291OrEligibleRIC : Nat := 0
  foreignFlowThroughBP : List Nat := []
  indirectInterestEnded : Bool := false
  soldByActualOwner : Bool
  longTerm : Bool
  value : Nat
  confirmedAttributedLotAndDates : Bool
  deriving Repr, ToJson, FromJson

def marketableFund (x : MarkedElection) :=
  x.place != .unavailable || (x.ric && x.redeemableOrPublishesNAV)

def defaultChargeMark (x : MarkedElection) :=
  x.firstAfterStart && !x.ric && !x.qualifiedEntirePeriod

def startingSaleBasis (x : MarkedElection) :=
  min x.openingForSale (x.inherited1014WithElection.getD x.openingForSale)

def initialForeignMark (x : MarkedElection) : Markets.PFMark :=
  let initial := max (startingSaleBasis x+x.immigrationSpread) (x.firstUSYearJanuaryValue.getD 0)
  ⟨initial,x.openingCalifornia,x.priorInclusions+x.priorFirstYear1291OrEligibleRIC-x.priorDeductions⟩

def indirectForeignExit (x : MarkedElection) :=
  x.soldByActualOwner || (x.indirectInterestEnded && !x.foreignFlowThroughBP.isEmpty)

def effectiveMark (x : MarkedElection) :=
  x.ownerUSorCFC && x.testedPfic && marketableFund x && x.effective && !x.consentRevoked &&
    x.confirmedAttributedLotAndDates && x.foreignFlowThroughBP.all (fun p => p>0 && p≤10000)

structure PositionMark where
  report : Markets.MarkResult
  saleBasisClosing : Option Nat
  ricInterestCents : Nat
  deriving Repr, DecidableEq, ToJson

/-- Reg. §1.1296-1(d)(5). The immigration increase applies solely
    to §1296. Annual basis movements also adjust the §1001 basis. -/
def annualMark (x : MarkedElection) : Option PositionMark := do
  let b := initialForeignMark x
  let basis := startingSaleBasis x
  guard (effectiveMark x && !defaultChargeMark x && b.unreversed ≤ basis)
  let sold := indirectForeignExit x
  let mark := Markets.markEntry b x.value sold x.longTerm
  let interest := if x.ric && x.firstAfterStart && !x.precedingRICMark && !x.qualifiedEntirePeriod
    then x.firstRICInterestCents else 0
  if sold then
    let gain := (x.value : Int)-basis
    let normal := if gain ≥ 0 then max 0 mark.us.ordinary else max gain mark.us.ordinary
    let result := {Markets.categorized x.longTerm (gain-normal) with ordinary := normal}
    return ⟨{mark with us := result},none,interest⟩
  let endBasis := ((basis : Int)+mark.us.ordinary).toNat
  return ⟨mark,some endBasis,interest⟩

def marketFundRows (x : MarkedElection) : TradeRows :=
  let active := effectiveMark x
  let b := initialForeignMark x
  let sale := indirectForeignExit x
  let transfer := !x.foreignFlowThroughBP.isEmpty
  let a := annualMark x
  let ok := a.isSome
  let regular := ok && !sale
  let r := a.getD ⟨⟨none,{},{}⟩,none,0⟩
  let n := r.report.us.ordinary
  let up := regular && n>0
  let down := regular && x.value<b.federalBasis
  let first := active && defaultChargeMark x
  let ric := x.ric && active && x.firstAfterStart
  let cfc := x.ownerCFC && active
  let eligible := marketableFund x
  let place := x.place
  [[impactIf regular r.report.us,checkIf (active && !first && !ok) "Reconcile prior basis and unreversed inclusions"],
   [valueIf up n],[valueIf down (-n)],
   [valueIf down (b.federalBasis-x.value : Nat)],[valueIf down b.unreversed],
   [valueIf regular (r.saleBasisClosing.getD 0)],[valueIf up n],[valueIf down (-n)],
   [traceIf (regular && transfer) "Attributed stock"],[valueIf (regular && transfer) n],
   [traceIf (regular && transfer) "Carry signed adjustment through intermediate interests"],
   [valueIf (ok && n>0) n],[valueIf (ok && n<0) (-n)],
   [valueIf down (-n)],[valueIf (ok && sale && n<0) (-n)],
   [traceIf (ok && n<0) "Deduct ordinary portion above the line"],
   [traceIf (regular && !cfc) "Source as sale of stock"],
   [valueIf active b.unreversed],[valueIf active x.priorInclusions],
   [valueIf active x.priorDeductions],[valueIf active x.priorFirstYear1291OrEligibleRIC],
   [traceIf eligible "Eligible market"],[traceIf eligible "Marketable stock"],
   [traceIf (place == .national || place == .approved) "Regular trading"],
   [traceIf (place == .national) "SEC exchange or national market"],
   [traceIf (place == .approved) "Approved exchange or market"],
   [traceIf (place == .comparableRedeemable) "Eligible comparable foreign fund redeemable at NAV"],
   [traceIf (place == .eligibleOption) "Eligible option over marketable stock"],
   [traceIf (x.ric && x.redeemableOrPublishesNAV) "Treat all direct and indirect PFIC holdings as marketable"],
   [traceIf cfc "CFC owns PFIC"],[traceIf cfc "Apply US holder rules except source subsection"],
   [traceIf cfc "Coordinate subpart F"],[valueIf (cfc && up) n],[valueIf (cfc && down) (-n)],
   [traceIf (active && transfer) "Regulation-qualified foreign flow-through"],
   [ratioIf (active && transfer) (x.foreignFlowThroughBP.foldl Nat.mul 1 : Nat) (10000^x.foreignFlowThroughBP.length)],
   [traceIf (active && transfer && sale) "Indirect exit"],
   [traceIf (active && transfer && x.indirectInterestEnded) "Attributed ownership ended"],
   [traceIf (active && transfer && x.soldByActualOwner) "Holder disposed"],
   [impactIf (ok && transfer && sale) r.report.us],
   [valueIf (x.ric && up) n],
   [valueIf x.inherited1014WithElection.isSome (startingSaleBasis x)],
   [traceIf first "Apply §1291 transition charge"],
   [traceIf first "Apply §1291 to first-year distributions and dispositions"],
   [valueIf (first && !sale) (x.value-b.federalBasis : Nat)],
   [traceIf (active && x.qualifiedEntirePeriod) "QEF throughout applicable post-1986 periods"],
   [traceIf ric "RIC transition"],[traceIf ric "No §1291 distribution or disposition inclusion"],
   [ratioIf ric r.ricInterestCents 100],[traceIf (ric && x.precedingRICMark) "Preceding mark prevents interest charge"],
   [traceIf (ric && r.ricInterestCents>0) "Tax increase not deductible"],
   [traceIf active "Continue election"],[traceIf (!eligible) "Terminate when no longer marketable"],
   [traceIf x.consentRevoked "Secretary consented"],[valueIf x.firstUSYearJanuaryValue.isSome b.federalBasis]]

def entryBasisCase (sold : Bool) : MarkedElection :=
  {place := .approved,ownerUSorCFC := true,testedPfic := true,effective := true,
   openingForSale := if sold then 60 else 50,openingCalifornia := 50,
   immigrationSpread := if sold then 50 else 0,firstUSYearJanuaryValue := if sold then none else some 100,
   priorInclusions := if sold then 10 else 0,soldByActualOwner := sold,
   longTerm := true,value := if sold then 120 else 110,confirmedAttributedLotAndDates := true}

theorem new_us_owner_keeps_separate_sale_basis :
    ((annualMark (entryBasisCase false)).bind (·.saleBasisClosing)) = some 60 ∧
    (annualMark (entryBasisCase true)).map (fun y =>
      (y.report.us.ordinary,y.report.us.capital.long,y.report.ca.capital.long)) = some (10,50,70) :=
  by decide +kernel

theorem ordinary_mark_loss_is_capped :
    let x := {(entryBasisCase true) with immigrationSpread := 0,value := 28}
    (annualMark x).map (fun y => (y.report.us.ordinary,y.report.us.capital.long)) = some (-10,-22) ∧
    (annualMark {x with soldByActualOwner := false}).map (fun y =>
      (y.report.us.ordinary,y.report.us.capital.long)) = some (-10,0) := by decide +kernel

inductive ForeignMarkQuestion where
  | traded (facts : MarkedElection)
  deriving Repr, ToJson, FromJson

def foreignMarkPlan : ForeignMarkQuestion → Plan TradeEffect
  | .traded x => ⟨"US:1296",marketFundRows x⟩

abbrev foreignMarkRule := readPlan foreignMarkPlan
theorem foreignMark_cases (k : String) (x : ForeignMarkQuestion) (v : Judgments TradeEffect) :
    resolve (foreignMarkRule k) x = some v ↔ permits (foreignMarkRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
