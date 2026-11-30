import TaxLaw.ShortSecurityPositions
import TaxLaw.CoveredCalls

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open Markets (Entry possible laterYear)

inductive OptionSettlement where
  | closesOrExpires
  | cashOrOtherProperty
  | actualStock (strikeTotal : Nat)
  | exerciseOn1256 (coveredOption1256 : Bool) (priorMark : Int)
  deriving Repr, DecidableEq, ToJson, FromJson

structure SecurityOption where
  terms : Markets.OptionExit
  settlement : OptionSettlement := .closesOrExpires
  put : Bool := false
  stockDate : Option Date := none
  stockBasis : Nat := 0
  identifiedForPut : Bool := false
  soldOnlyIdentifiedStock : Bool := false
  grantor1234Property : Bool := true
  ordinaryOptionBusiness : Bool := false
  heldForCustomers : Bool := false
  saleGainOtherwiseOrdinary : Bool := false
  qualifiedCoveredCall : Option Disposition.Call := none
  otherHoldingPeriodDeferralAndCharacterRulesResolved : Bool
  deriving Repr, ToJson, FromJson

structure OptionPosting where
  recognized : Entry
  addToOldBasis : Nat := 0
  newStockBasis : Option Nat := none
  netStockProceeds : Option Int := none
  restartStockHoldingPeriod : Option Date := none
  deriving Repr, DecidableEq, ToJson

def marriedPutTreatment (q : SecurityOption) :=
  let t := q.terms
  Markets.pairedPut (q.put && !t.writtenNondealer && q.stockDate == some t.opened && t.opened.stamp>19540816)
    q.identifiedForPut (q.settlement != .closesOrExpires) q.soldOnlyIdentifiedStock t.premium

def restartOnPut (q : SecurityOption) :=
  q.put && !q.terms.writtenNondealer && !(marriedPutTreatment q).1 &&
    q.stockDate.any (fun d => !laterYear d q.terms.opened)

def priceSecurityOption (q : SecurityOption) : Option OptionPosting := do
  let o := q.terms
  let written := o.writtenNondealer
  guard (q.otherHoldingPeriodDeferralAndCharacterRulesResolved && possible o.opened o.terminated &&
    (!o.lapsed || (o.closingAmount == 0 && q.settlement == .closesOrExpires)) &&
    q.stockDate.all (fun d => possible d o.terminated))
  let paired := marriedPutTreatment q
  if paired.1 && o.lapsed then return {recognized := {},addToOldBasis := paired.2}
  guard (!o.excludedFrom1234 && !q.heldForCustomers && !q.ordinaryOptionBusiness &&
    (!written || q.grantor1234Property))
  let covered ← q.qualifiedCoveredCall.mapM Disposition.optionTerms
  guard (covered.all (fun t => !q.put && written && t.outside1092a))
  let restart := restartOnPut q
  match q.settlement with
  | .actualStock strike =>
    guard (o.underlyingCapital)
    if written == q.put then
      guard (!written || o.premium ≤ strike)
      let cost := if written then strike-o.premium else strike+o.premium
      return {recognized := {},newStockBasis := some cost}
    let start ← q.stockDate
    let proceeds := if written then (strike:Int)+o.premium else (strike:Int)-o.premium
    let disposition := proceeds-q.stockBasis
    let long := if covered.any (·.suspendStockPeriod) then laterYear start o.opened
      else !restart && laterYear start o.terminated
    return {recognized := Markets.categorized long disposition,netStockProceeds := some proceeds}
  | .exerciseOn1256 section1256 prior =>
    let net := Markets.optionGain o-prior
    guard (section1256 || prior == 0)
    return {recognized := if section1256 then Markets.fortySixty net else Markets.exit o}
  | .closesOrExpires | .cashOrOtherProperty =>
    let net := Markets.optionGain o
    let e := if !written && q.saleGainOtherwiseOrdinary && net>0 then {ordinary := net}
      else if restart && net>0 && o.underlyingCapital then Markets.categorized false net
      else if net<0 && covered.any (·.longOptionLoss) then Markets.categorized true net
      else Markets.exit o
    return {recognized := e,restartStockHoldingPeriod := if restart then some o.terminated else none}

def optionExitParagraphs (q : SecurityOption) : TradeRows :=
  let r := priceSecurityOption q
  let v := r.getD {recognized := {}}
  let o := q.terms
  let writer := o.writtenNondealer
  let paired := (marriedPutTreatment q).1 && o.lapsed
  let sale := q.settlement == .closesOrExpires || q.settlement == .cashOrOtherProperty
  let buyer := !writer && r.isSome
  let excepted := o.excludedFrom1234 || q.heldForCustomers || paired ||
    (q.saleGainOtherwiseOrdinary && Markets.optionGain o > 0)
  let future := match q.settlement with | .exerciseOn1256 .. => true | _ => false
  [[impactIf (buyer && sale && !excepted) v.recognized,
    valueIf v.newStockBasis.isSome (v.newStockBasis.getD 0),
    valueIf v.netStockProceeds.isSome (v.netStockProceeds.getD 0),
    impactIf (r.isSome && !sale && !future) v.recognized,
    checkIf r.isNone "Resolve inventory, business, covered-call, holding-period and settlement exceptions"],
   [dateIf (buyer && o.lapsed && !paired) o.terminated],
   [traceIf (!writer && excepted) "Apply purchaser exceptions"],
   [traceIf q.heldForCustomers "Option itself is inventory"],
   [valueIf (buyer && q.saleGainOtherwiseOrdinary && v.recognized.ordinary>0) v.recognized.ordinary],
   [valueIf (buyer && paired) v.addToOldBasis],
   [impactIf (writer && sale && r.isSome) v.recognized],
   [traceIf writer "Grantor tests"],[dateIf (writer && sale && !o.lapsed) o.terminated],
   [traceIf (writer && q.grantor1234Property) "Securities, commodities or commodity futures"],
   [traceIf q.ordinaryOptionBusiness "Ordinary granting business outside subsection (b)"],
   [impactIf (r.isSome && future) v.recognized],
   [impactIf (r.isSome && q.settlement == .cashOrOtherProperty) v.recognized],
   [traceIf (q.settlement == .cashOrOtherProperty) "Settlement available in cash or other property"]]

def investorCall (writer : Bool) : SecurityOption :=
  {terms := ⟨writer,true,false,1200,⟨2023,9,1⟩,⟨2025,2,4⟩,2400,false⟩,
   otherHoldingPeriodDeferralAndCharacterRulesResolved := true}

def expiresWithShares (sameDay : Bool) : SecurityOption :=
  let x := investorCall false
  {x with
    terms := {x.terms with closingAmount := 0,lapsed := true},
    put := true,stockDate := some ⟨2023,9,if sameDay then 1 else 2⟩,identifiedForPut := true}

theorem married_put_moves_loss_into_shares :
    (priceSecurityOption (expiresWithShares true)).map (fun v =>
      (v.addToOldBasis,v.recognized.net,v.restartStockHoldingPeriod)) = some (1200,0,none) ∧
    (priceSecurityOption (expiresWithShares false)).map (fun v =>
      (v.addToOldBasis,v.recognized.net,v.restartStockHoldingPeriod)) =
        some (0,-1200,some ⟨2025,2,4⟩) := by decide +kernel

def exercisedSecurity (writer put : Bool) : SecurityOption :=
  {investorCall writer with
    put,settlement := .actualStock 10000,stockDate := some ⟨2021,1,1⟩,stockBasis := 8000}

theorem premium_adjusts_stock_once :
    (priceSecurityOption (exercisedSecurity false false)).bind (·.newStockBasis) = some 11200 ∧
    (priceSecurityOption (exercisedSecurity true true)).bind (·.newStockBasis) = some 8800 ∧
    (priceSecurityOption (exercisedSecurity false true)).map (·.recognized.capital.long) = some 800 ∧
    (priceSecurityOption (exercisedSecurity true false)).map (·.recognized.capital.long) = some 3200 :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
