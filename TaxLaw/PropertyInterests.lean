import TaxLaw.ExitReturn
namespace TaxLaw.International
open Lean SourceReading Markets

-- Valuations reflect the required look-through and attribution.
-- Positive evidence of never having been a holding company is
-- different from the absence of a current domestic property.
structure Assets where
  usRealInterests : Nat
  otherRealty : Nat
  businessRemainder : Nat
  deriving Repr, ToJson, FromJson
def holdingCorp (x : Assets) :=
  decide (x.usRealInterests ≥ x.otherRealty+x.businessRemainder)
structure Interest where
  directUSorVirginIslandsLand : Bool
  domesticCorporationInterestNotJustDebt : Bool
  valuationsShorterHoldingOrFiveYears : List Assets
  allDatesProved : Bool
  noCurrentAndAllPriorCleansedAndNoPriorQIEOrPredecessor : Bool
  regularlyTradedClass : Bool
  isREIT : Bool
  maximumOwnedAfterAttribution : Fraction
  domesticControlQualifiedInvestment : Bool
  pensionOrQualifiedShareholderFullyExcepted : Bool
  deriving Repr, ToJson, FromJson
def cleanHistory (x : Interest) :=
  x.allDatesProved && !x.valuationsShorterHoldingOrFiveYears.isEmpty &&
    !x.valuationsShorterHoldingOrFiveYears.any holdingCorp
def smallHolder (reit : Bool) (p : Fraction) :=
  p.valid && (if reit then 10 else 20)*p.owned ≤ p.total
def except897 (x : Interest) :=
  x.pensionOrQualifiedShareholderFullyExcepted || (!x.directUSorVirginIslandsLand &&
    (cleanHistory x || x.noCurrentAndAllPriorCleansedAndNoPriorQIEOrPredecessor ||
     x.domesticControlQualifiedInvestment ||
     (x.regularlyTradedClass && smallHolder x.isREIT x.maximumOwnedAfterAttribution)))
def taxable897 (x : Interest) :=
  (x.directUSorVirginIslandsLand || x.domesticCorporationInterestNotJustDebt) && !except897 x
def qieDistributes (regularUSMarket reit : Bool) (maximumLastYear : Fraction)
    (gainAttributed : Nat) :=
  if regularUSMarket && smallHolder reit maximumLastYear then 0 else gainAttributed
def domesticControl (maxForeignValue : Fraction) :=
  maxForeignValue.valid && 2*maxForeignValue.owned < maxForeignValue.total

def nonresidentRealty : Article "US:897" :=
  ⟨checked (fun q : Interest × Int => q.1.directUSorVirginIslandsLand ||
     q.1.domesticCorporationInterestNotJustDebt) (fun q => except897 q.1)
     (fun q => (true,q.2)) (fun _ => (false,0))
     (fun q => if taxable897 q.1 then (true,q.2) else (false,0)) (by
        intro v a
        cases h : except897 v.1 <;> simp [taxable897,a,h])⟩
theorem opposite_inequalities :
    holdingCorp ⟨500,200,300⟩ ∧ !domesticControl ⟨50,100⟩ ∧
    smallHolder true ⟨10,100⟩ ∧ !smallHolder false ⟨10,100⟩ ∧
    qieDistributes true false ⟨5,100⟩ 6000 = 0 := by decide +kernel

-- §887 covers non-exempt §863(c)(2) receipts. A US office
-- and regularly scheduled service (or attributed leasing) are
-- necessary for connection. Both alone need not be sufficient.
structure SeaReceipt where
  usHalf863c2 : Nat
  possessionTaxed : Bool
  exempt883or872 : Bool
  fixedOfficeInvolved : Bool
  regularRoutesOrLeaseAttribution : Bool
  otherwiseConnected : Bool
def specialTransport (x : SeaReceipt) : Nat × Nat :=
  let a := x.usHalf863c2
  if x.possessionTaxed || x.exempt883or872 then (0,0)
  else if x.fixedOfficeInvolved && x.regularRoutesOrLeaseAttribution && x.otherwiseConnected
    then (a,0) else (0,4*a)
def trafficRate : Article "US:887" := ⟨direct (fun _ => true) specialTransport⟩
theorem no_two_routes (x : SeaReceipt) :
    (specialTransport x).1 = 0 ∨ (specialTransport x).2 = 0 := by
  unfold specialTransport; dsimp; split <;> simp_all; split <;> simp
end TaxLaw.International
