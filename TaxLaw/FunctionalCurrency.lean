import TaxLaw.TransitionTax
namespace TaxLaw.Overseas
open Lean SourceReading

structure TradingUnit where
  separateClearlyIdentifiedTrade : Bool
  separateBooks : Bool
  economicAndBooksCurrency : Option String
  primarilyDollars : Bool
  keepsDollarsOrApproximatesSeparateTransactions : Bool
  permittedEffectiveDollarElection : Bool
  prior : Option String
def businessUnit (t : TradingUnit) := t.separateClearlyIdentifiedTrade && t.separateBooks
def functional (t : TradingUnit) : Option String :=
  if !businessUnit t || t.primarilyDollars ||
     (t.keepsDollarsOrApproximatesSeparateTransactions && t.permittedEffectiveDollarElection) then some "USD"
  else t.economicAndBooksCurrency
def money : Article "US:985" :=
  ⟨direct (fun _ => true)
    (fun t => (functional t).map (fun c => (c,t.prior.any (· != c))))⟩
inductive Exchange where
  | distribution | stock1248 | lastDay956 | inclusion951or1293 | otherUnit
inductive Quote where
  | spotIncomeDay | spotLastDay | corporateYearAverage | unitYearAverage
  | accrualOfIncome | relatedTaxYearAverage | payment | originalPayment
  deriving DecidableEq, Repr, ToJson
def quote : Exchange → Quote
  | .distribution | .stock1248 => .spotIncomeDay
  | .lastDay956 => .spotLastDay
  | .inclusion951or1293 => .corporateYearAverage
  | .otherUnit => .unitYearAverage
def translation : Article "US:989" :=
  ⟨direct (fun _ : TradingUnit × Exchange => true)
    (fun (u,e) => (businessUnit u,quote e))⟩

structure TaxRateChoice where
  regulatedFundAccruedIncome : Bool
  accruedTax : Bool
  paidBeforeRelatedYearOrAfterTwoYears : Bool
  inflationary : Bool
  denominatedOutsideFunctional : Bool
  effectiveElection : Bool
  creditOrRefund : Bool
def taxQuote (t : TaxRateChoice) : Quote :=
  if t.regulatedFundAccruedIncome then .accrualOfIncome
  else if t.accruedTax && !t.paidBeforeRelatedYearOrAfterTwoYears && !t.inflationary &&
     !(t.denominatedOutsideFunctional && t.effectiveElection) then .relatedTaxYearAverage
  else if t.creditOrRefund then .originalPayment else .payment
def oldTaxedOrdinary (paidDollars originalDollars : Nat) : Int := paidDollars-originalDollars
def translationTax : Article "US:986" :=
  ⟨direct (fun _ : TaxRateChoice × Nat × Nat => true)
    (fun (t,a,b) => (taxQuote t,oldTaxedOrdinary a b))⟩
theorem sameCurrencyElection (t : TaxRateChoice) (h : t.denominatedOutsideFunctional = false) :
    taxQuote {t with effectiveElection := true} = taxQuote {t with effectiveElection := false} := by
  simp [taxQuote,h]
theorem no_fx_loss (a b : Nat) : oldTaxedOrdinary a b + b = a := by
  unfold oldTaxedOrdinary; omega

structure BranchItem where
  signedLocal : Int
  dollars : Nat
  localPerQuote : Nat
def inDollars (v : BranchItem) : Int :=
  let n := DRD.ratio v.dollars v.localPerQuote v.signedLocal.natAbs
  if v.signedLocal < 0 then -(n:Int) else n
def foreignUnits : Article "US:987" :=
  ⟨direct (fun x : List BranchItem × Int => !x.1.isEmpty &&
        x.1.all (fun v => v.dollars > 0 && v.localPerQuote > 0))
    (fun (units,recognizedOrdinaryTransferAdjustments) =>
       (units.map inDollars).sum+recognizedOrdinaryTransferAdjustments)⟩

-- Use cents here because crossing $200 by a cent removes the
-- entire exclusion. Outside §988, no character or basis is assumed.
inductive FXScope where
  | individualPersonal (currencyDisposition : Bool)
  | business (covered988 identifiedEligibleCapitalContract straddle : Bool)
  deriving Repr, ToJson, FromJson
structure CurrencyCase where
  kind : FXScope
  changeCents : Int
  deriving Repr, ToJson, FromJson
inductive FXKind where
  | personalExclusion | external | ordinary | electedCapital
  deriving DecidableEq, Repr, ToJson
structure FX where
  kind : FXKind
  excludedCents : Nat
  otherCents : Int
  deriving DecidableEq, Repr, ToJson
def convert (x : CurrencyCase) : FX :=
  let v := x.changeCents
  match x.kind with
  | .individualPersonal a =>
     if a && v > 0 && v ≤ 20000 then ⟨.personalExclusion,v.toNat,0⟩ else ⟨.external,0,v⟩
  | .business applies identified straddle =>
     if !applies then ⟨.external,0,v⟩
     else if identified && !straddle then ⟨.electedCapital,0,v⟩ else ⟨.ordinary,0,v⟩
def currency : Article "US:988" := ⟨direct (fun _ => true) convert⟩
def priceFX (x : CurrencyCase) : Except String FX := .ok (convert x)
def travelFX (v : Int) : CurrencyCase := ⟨.individualPersonal true,v⟩
def forwardFX (yes : Bool) : CurrencyCase := ⟨.business true true yes,60000⟩
theorem no_first_200 : convert (travelFX 20000) = ⟨.personalExclusion,20000,0⟩ ∧
    convert (travelFX 20001) = ⟨.external,0,20001⟩ ∧
    (convert (forwardFX true)).kind = .ordinary := by decide +kernel
end TaxLaw.Overseas
