import TaxLaw.ForeignExporterInvestment
import TaxLaw.FactoringBoycottIncome
import TaxLaw.ControlledBranchTransactions
import TaxLaw.BaseIncomeAfterExceptions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Markets (Fraction)
open Overseas (BaseGroup InclusionAccount)
inductive DeficitActivity where
  | sales | services | insuranceOrPassive | financialPassive | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure EarlierDeficit where
  activity : DeficitActivity
  beginningYear : Nat
  cfcThen : Bool
  earlierActiveBusiness : Bool
  unabsorbed : Nat
  actualThen : Fraction
  -- The 2017 redesignation left historical cross-references in §952(c)(1)(B)(ii).
  earlierLawAdmitsDeficit : Option Bool := none
  deriving Repr, ToJson, FromJson
structure ChainShortfall where
  activity : DeficitActivity
  elected : Bool
  yearEndsWithin : Bool
  sameCountry : Bool
  ownsOtherThroughout : Bool
  otherOwnsThroughout : Bool
  intermediateNotCommonParent : Bool
  activeBusiness : Bool
  available : Nat
  deriving Repr, ToJson, FromJson
structure CappedCompany where
  items : List EarningsItem
  profit : Overseas.ForeignEP
  totalNetForBoycott : Nat
  otherwiseIncludedForBoycott : Nat
  cooperation : Option GroupCooperation
  governmentIllegalFCPA : Nat
  from901jDirectAndViaOthers : Nat
  allocated901jDeductions : Nat
  openingDeferred : Nat
  otherDistributionsFromThatAccount : Nat
  proRata : Fraction
  activity : DeficitActivity
  activeBusiness : Bool
  incomeSameActivityAfterCap : Nat
  old : EarlierDeficit
  chain : ChainShortfall
  sameCountryElectionAllAffiliates : Bool
  exporter : Option ForeignExportTrade := none
  fullYearOneClassAndSingleDeficitActivityVerified : Bool
  deriving Repr, ToJson, FromJson
def qualifyingDeficitActivity (k : DeficitActivity) (both : Bool) : Bool :=
  match k with
  | .sales | .services => true
  | .insuranceOrPassive | .financialPassive => both
  | .other => false
def matchedDeficit (x : CappedCompany) :=
  let p := x.old
  p.activity == x.activity && qualifyingDeficitActivity x.activity (x.activeBusiness && p.earlierActiveBusiness) &&
  p.cfcThen && (p.beginningYear ≥ 1987 || (p.beginningYear > 1962 && p.earlierLawAdmitsDeficit == some true))
def matchedChain (x : CappedCompany) :=
  let v := x.chain
  v.elected && v.yearEndsWithin && v.sameCountry && v.intermediateNotCommonParent &&
  (v.ownsOtherThroughout || v.otherOwnsThroughout) && x.activity == v.activity &&
  qualifyingDeficitActivity x.activity (x.activeBusiness && v.activeBusiness)
def connectedRemoved (x : CappedCompany) :=
  ((x.items.filter exemptConnected).map (fun e => e.item.gross-e.item.allocableDeductions)).sum
def sanctionsAdded (x : CappedCompany) := x.from901jDirectAndViaOthers-x.allocated901jDeductions
def boycottAdded (x : CappedCompany) : Option Nat := do
  let some b := x.cooperation | return 0
  let removed := x.otherwiseIncludedForBoycott+connectedRemoved x
  guard (removed ≤ x.totalNetForBoycott && b.remainingCFCIncome == x.totalNetForBoycott-removed)
  let all ← boycottAmounts b
  return all.2.1
structure OperatingOffset where
  account : InclusionAccount
  beforeDeficit : Nat
  currentHistoryShare : Nat
  originalHistoryShare : Nat
  historicTaken : Nat
  electedChainTaken : Nat
  exporterTaken : Nat
  taxable : Nat
  recaptureClose : Nat
  deriving Repr, DecidableEq, ToJson
def incomeAndDeficits (x : CappedCompany) : Option OperatingOffset := do
  let p := x.old
  let full := x.proRata.owned == x.proRata.total
  guard (x.fullYearOneClassAndSingleDeficitActivityVerified && x.proRata.valid && p.actualThen.valid &&
    x.allocated901jDeductions ≤ x.from901jDirectAndViaOthers &&
    x.profit.distributionBarredByForeignLaw ≤ x.profit.earnings &&
    x.items.all validFBCItem &&
    p.beginningYear < 2025 && (p.unabsorbed == 0 || p.beginningYear ≥ 1987 || p.earlierLawAdmitsDeficit.isSome) &&
    (!(matchedChain x || x.exporter.isSome) || full))
  let boycott ← boycottAdded x
  let extra := boycott+x.governmentIllegalFCPA+sanctionsAdded x
  let k := bases954 x.items
  let before := ((x.items.filter (countedBeforeHighTax k)).map netOfItem).sum
  let net := earnedFBC x.items
  -- Overlapping §952(c) and high-tax or full-inclusion categories
  -- require regulatory ordering beyond this single-activity account.
  guard ((before == net || (extra+before ≤ Overseas.distributable x.profit &&
          x.incomeSameActivityAfterCap == 0 && x.openingDeferred == 0)) &&
    (!k.includeOrdinary || x.openingDeferred == 0))
  let s := Overseas.subpartAccount ⟨[],net+extra,x.profit,x.openingDeferred⟩
  let base := International.weight (s.current+s.restored) x.proRata
  guard (x.otherDistributionsFromThatAccount ≤ s.pending && x.incomeSameActivityAfterCap ≤ s.current+s.restored)
  let offsettable := min base (International.weight x.incomeSameActivityAfterCap x.proRata)
  let now := International.weight p.unabsorbed x.proRata
  let thenShare := International.weight p.unabsorbed p.actualThen
  let prior := if matchedDeficit x then min offsettable (min now thenShare) else 0
  let chain := if matchedChain x then min (offsettable-prior) x.chain.available else 0
  let reduction ← match x.exporter with
    | some company => do
      guard (((taxableTrades company).map exportNet).sum ≤ net-earnedInsurance x.items)
      computedTradeCut company
    | none => some 0
  let trade := min (base-prior-chain) reduction
  return ⟨s,base,now,thenShare,prior,chain,trade,base-prior-chain-trade,s.pending-x.otherDistributionsFromThatAccount⟩
def sameCountrySales (related : Bool) : CappedCompany :=
  let sales : BaseGroup := ⟨.buySell true false false false false,72000,18000,false,0,0⟩
  let other : BaseGroup := ⟨.other,90000,74000,false,0,0⟩
  ⟨[{item := sales},{item := other}],⟨70000,24000,true⟩,70000,54000,none,0,0,0,1500,0,
    ⟨1,1⟩,.sales,true,46000,⟨.sales,2023,true,true,25000,⟨1,2⟩,none⟩,
    ⟨.sales,true,true,true,related,false,true,true,44000⟩,false,none,true⟩
theorem limit_then_history_then_chain :
    incomeAndDeficits (sameCountrySales true) = some ⟨⟨54000,46000,0,9500⟩,46000,25000,12500,12500,33500,0,0,9500⟩ ∧
    (incomeAndDeficits (sameCountrySales false)).map (·.taxable) = some 33500 ∧
    (incomeAndDeficits {sameCountrySales false with exporter := some (overseasMachinery 100)}).map (·.taxable) = some 29000 :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
