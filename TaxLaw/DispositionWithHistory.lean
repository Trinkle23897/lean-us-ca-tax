import TaxLaw.BasisInSuccessiveYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Disposition

inductive SourceOfBasis where
  | cost (purchase : Price)
  | predecessorGift (item : TransferredGift)
  | inheritance (item : DeathBasis)
  | transferForSpouse (item : Spousal)
  | specializedHeir (item : Farm)
  deriving Repr, ToJson, FromJson

def SourceOfBasis.first (s : SourceOfBasis) : Option Wealth.Basis :=
  let both := fun n => Wealth.Basis.mk n n
  match s with
  | .cost x => if x.controllingBasis.isSome || x.buyerOwnRealPropertyTax≤x.cost
                 then some (both (price x)) else none
  | .predecessorGift x => x.basis
  | .inheritance x => x.basis.map both
  | .transferForSpouse x => if spousal x then some (both (treatedGift x).2) else none
  | .specializedHeir x =>
     if x.executorOrCoveredTrusteeToQualifiedHeir && x.election2032A then (farm x).2.map both else none

inductive Interest1001 where
  | whole | life | years | trustIncome
  deriving BEq, Repr, ToJson, FromJson

structure SaleHistory where
  origin : SourceOfBasis
  changes : List AdjustmentLot := []
  debtFrom108 : Option DebtAdjustment := none
  investmentAccount : Option Securities := none
  electionByNominee : Bool := false
  netMoney : Nat
  propertyFMV : Nat := 0
  reimbursementOfBuyerTax : Nat := 0
  buyerPaymentOfSellerTax : Nat := 0
  interest : Interest1001 := .whole
  gainBasisOfTermInterest : Nat := 0
  lossBasisOfTermInterest : Nat := 0
  entireInterest : Bool := false
  installmentOrSpecialRecognition : Bool := false
  wholeFairValueForDeductibleBargain : Option Nat := none
  deriving Repr, ToJson, FromJson

namespace SaleHistory
def adjusted (x : SaleHistory) : Option Wealth.Basis := do
  let b ← x.origin.first
  let adjustments ← x.changes.mapM AdjustmentLot.delta
  let delta := adjustments.sum - (x.debtFrom108.map (·.used)).getD 0
  let gain := (b.gain:Int)+delta
  let loss := (b.loss:Int)+delta
  guard (0≤loss && loss≤gain)
  return ⟨gain.toNat,loss.toNat⟩

def transfer (x : SaleHistory) : Option Disposition.Sale := do
  let b ← x.adjusted
  let input : Disposition.Sale := ⟨x.netMoney,x.propertyFMV,x.reimbursementOfBuyerTax,
    x.buyerPaymentOfSellerTax,b,x.interest != .whole,⟨x.gainBasisOfTermInterest,x.lossBasisOfTermInterest⟩,
    x.entireInterest,x.installmentOrSpecialRecognition⟩
  guard (validSale input)
  return input

def realizedGain (x : SaleHistory) : Option Int := do
  let d ← x.transfer
  let proceeds := realized d
  match x.wholeFairValueForDeductibleBargain with
  | none => return profitLoss d
  | some value =>
    let g := (termBasis d).gain
    guard (value>0 && proceeds≤value && g≤value)
    return ↑(Savings.rounded (proceeds*(value-g)) value)

def now (x : SaleHistory) := if x.installmentOrSpecialRecognition then none else x.realizedGain
def rows1001 (x : SaleHistory) : List EstimateLine :=
  let s := x.transfer
  let normal := x.now
  let term := x.interest != .whole
  let basis := (s.map termBasis).map (·.gain)
  let t := metTest
  [signedLine x.realizedGain.isSome (x.realizedGain.getD 0) ++
     missingEstimate x.realizedGain.isNone "Check both bases, special transfers and any loss on a bargain sale.",
   knownDollars (s.map realized),baseLine s.isSome x.reimbursementOfBuyerTax,baseLine s.isSome x.buyerPaymentOfSellerTax,
   signedLine normal.isSome (normal.getD 0),
   missingEstimate x.installmentOrSpecialRecognition "Apply the applicable special recognition provisions.",
   knownDollars (if term then basis else none),t term,t (x.interest== .life),t (x.interest== .years),
   t (x.interest== .trustIncome),t (term && x.entireInterest)]
def rows1011 (x : SaleHistory) :=
  let g := (x.adjusted.map (·.gain))
  let loss := x.adjusted.map (·.loss)
  let amount := (x.transfer.map realized).getD 0
  let whole := x.wholeFairValueForDeductibleBargain.getD 0
  [knownDollars g ++ knownDollars loss,fractionLine (whole>0 && amount≤whole && x.transfer.isSome)
     ((g.getD 0)*amount) whole]
def rows1012 (x : SaleHistory) : List EstimateLine :=
  let s := x.investmentAccount
  let p := s.map conventions
  let combine := s.any (·.ricOrNomineeElection)
  let tax := match x.origin with | .cost z => some z.buyerOwnRealPropertyTax | _ => none
  let plan := s.any (·.dividendPlanOfIdenticalStock)
  let transferred := p.bind (·.costOnTransfer)
  let t := metTest
  [knownDollars (x.origin.first.map (·.gain)),knownDollars tax,t (p.any (·.accountByAccount)),
   t (p.any (·.split2012)),t (combine && !x.electionByNominee),t combine,t (p.any (·.treatCoveredEvenIfOlder)),
   t (combine && x.electionByNominee),t (s.any (·.specifiedDispositionAfterApplicable6045g)),
   t (p.any (·.useRICMethodsInPlan)),signedLine transferred.isSome (transferred.getD 0),
   t plan,t (p.any (·.averageOnAllPlanStock)),t plan,t plan,t plan]
end SaleHistory

def directions1023 (corporate : Bool) : List EstimateLine :=
  [taxLine corporate "§301(c)(2) reduces basis.",taxLine (!corporate) "Apply title 46, chapter 533."]

def saleAfterGift (received : Nat) : SaleHistory :=
  {origin:= .predecessorGift unappreciatedGift,netMoney:=received}
def adjustedVehicle : SaleHistory :=
  {origin:= .cost ⟨35000,0,none⟩,changes:=[lowWear],debtFrom108:=some consumedDebt,netMoney:=15000}

theorem dual_basis_or_adjustments_before_sale :
    (saleAfterGift 6000).now=some (-1000) ∧ (saleAfterGift 8000).now=some 0 ∧
    (saleAfterGift 13000).now=some 1000 ∧ adjustedVehicle.now=some 2200 ∧
    ({adjustedVehicle with installmentOrSpecialRecognition:=true} : SaleHistory).now=none :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
