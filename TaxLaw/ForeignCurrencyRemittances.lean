import TaxLaw.ForeignLevyExchangeRate

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
structure CashTransfer987 where
  localToOwner : Int
  effectiveQuote : PriceQuote
  deriving Repr, ToJson, FromJson
-- The 2024 final regulations, first applicable for this calendar
-- year's U.S. owner. Each QBU has only cash, no debt or historic items.
-- Income uses a single yearly average. All recognized items arise
-- in the same foreign branch basket. No suspended or deferred losses,
-- current-rate election, ratable transition election, or successor.
structure BranchRemittance where
  currency : UnitCurrency
  incomeLocal : Int
  average : PriceQuote
  openingCash : Nat
  beginning : PriceQuote
  endingCash : Nat
  ending : PriceQuote
  transfers : List CashTransfer987
  openingUnrecognizedGain : Nat
  annualRecognition : Bool
  terminated : Bool
  firstApplication2025CashOnlyNonHyperinflationaryUnrestricted : Bool
  deriving Repr, ToJson, FromJson
def sentLocal (x : BranchRemittance) := (x.transfers.map (·.localToOwner)).sum
def translations987 (x : BranchRemittance) :=
  (x.transfers.map (fun p => p.effectiveQuote.signedUSD p.localToOwner)).sum
def branchChange (x : BranchRemittance) :=
  (x.ending.usd x.endingCash:Int)-x.beginning.usd x.openingCash+translations987 x-x.average.signedUSD x.incomeLocal
def portion987 (x : BranchRemittance) : Markets.Fraction :=
  let sent := (sentLocal x).toNat
  if x.annualRecognition || x.terminated then ⟨1,1⟩
  else if sent == 0 then ⟨0,1⟩
  else ⟨sent,x.endingCash+sent⟩
def attributed987 (x : BranchRemittance) :=
  let p := portion987 x
  Overseas.inDollars ⟨x.openingUnrecognizedGain+branchChange x,p.owned,p.total⟩
structure MarkedBranch where
  operatingUSD : Int
  yearCurrencyChange : Int
  ordinaryOnRemittance : Int
  unrecognizedClose : Int
  deriving Repr, DecidableEq, ToJson
def simpleRemittanceYear (x : BranchRemittance) :=
  (businessCurrency x.currency).any (· != "USD") && x.firstApplication2025CashOnlyNonHyperinflationaryUnrestricted &&
    x.beginning.positive && x.average.positive && x.ending.positive &&
    x.transfers.all (fun t => t.effectiveQuote.positive) &&
    (x.endingCash:Int) == x.openingCash+x.incomeLocal-sentLocal x &&
    (!x.terminated || x.endingCash == 0)
def singleUnit987 (x : BranchRemittance) : Option MarkedBranch :=
  let yearly := branchChange x
  let recognition := attributed987 x
  if simpleRemittanceYear x then
    some ⟨x.average.signedUSD x.incomeLocal,yearly,recognition,x.openingUnrecognizedGain+yearly-recognition⟩
  else none
def translatedTogether (xs : List BranchRemittance) : Option (Int × Int × Int) := do
  guard (!xs.isEmpty && (xs.map (·.annualRecognition)).eraseDups.length == 1)
  let units ← xs.mapM singleUnit987
  return ((units.map (·.operatingUSD)).sum,(units.map (·.ordinaryOnRemittance)).sum,(units.map (·.unrecognizedClose)).sum)
def branch987Rows (xs : List BranchRemittance) : List Finding :=
  let r := translatedTogether xs
  let amt := fun n => balanceIf r.isSome n
  let t := r.getD (0,0,0)
  let fraction := xs.head?.map portion987
  let q := fraction.getD ⟨0,1⟩
  [amt (t.1+t.2.1) ++ reviewIf r.isNone "Check QBU cash movements, translation conventions and transition or loss rules.",
   countIf r.isSome xs.length,amt t.1,amt t.2.1 ++ amt t.2.2,
   ratioIf r.isSome q.owned q.total,
   amt t.2.1 ++ instructionIf r.isSome "Ordinary foreign branch income or loss on the established source facts."]
def cashBranchYear (annual : Bool) : BranchRemittance :=
  ⟨euroBooks,30000,⟨11,10⟩,100000,⟨1,1⟩,120000,⟨12,10⟩,[⟨10000,⟨12,10⟩⟩],0,annual,false,true⟩
theorem recognition_on_branch_remittance :
    singleUnit987 (cashBranchYear false) = some ⟨33000,23000,1769,21231⟩ ∧
    singleUnit987 (cashBranchYear true) = some ⟨33000,23000,23000,0⟩ ∧
    (singleUnit987 {cashBranchYear false with endingCash := 119999}).isNone := by decide +kernel
theorem branch_rolls_forward (x : BranchRemittance) (r : MarkedBranch) (h : singleUnit987 x = some r) :
    r.ordinaryOnRemittance + r.unrecognizedClose = x.openingUnrecognizedGain + r.yearCurrencyChange := by
  simp only [singleUnit987] at h
  split at h
  · cases Option.some.inj h
    dsimp
    omega
  · contradiction
end TaxLaw.CorporateEarningsLaw
