import TaxLaw.MarineActivity
namespace TaxLaw.JointCondition
open Lean
open California.Sales
structure MarineSale where
  sale : Transaction
  craftOrIncorporatedComponentOrCoveredService : Bool
  craft : Marine
  activityAndMeasurementPeriodsVerified : Bool
  otherwiseTaxableOnlyThisExemptionClaimed : Bool
  deriving Repr,ToJson,FromJson
structure MarineQuote where
  literalGrant : Bool
  regulation1594 : Bool
  lowHirePresumption : Bool
  fishingBelowPresumption : Bool
  bill : Option California.Sales.Receipt
  deriving Repr,ToJson,DecidableEq

def resolveBoat (x : MarineSale) : Except String MarineQuote := do
  let m := x.craft
  if !x.activityAndMeasurementPeriodsVerified || m.hiredOffshoreFunctionalTime > m.functionalTime then
    throw "Review the vessel, lessee uses, time log and reporting periods under Regulation 1594."
  match x.sale.treatment with
  | .ordinary => pure ()
  | _ => throw "Resolve overlapping claims separately."
  let bare ← California.Sales.compute x.sale
  let a := x.craftOrIncorporatedComponentOrCoveredService && qualifies6368 true m
  let b := x.craftOrIncorporatedComponentOrCoveredService && qualifies6368 false m
  let due := if a != b then none
    else if a then some {bare with baseCents := 0,partialBaseCents := 0,
                                    grossCents := 0,creditCents := 0,netCents := 0}
    else if x.otherwiseTaxableOnlyThisExemptionClaimed then some bare else none
  return ⟨a,b,lowHire m,m.fishingReceiptsCents < 2000000,due⟩

theorem ambiguous_lease (x : MarineSale) (q : MarineQuote) (ok : resolveBoat x = .ok q) :
    (q.literalGrant ≠ q.regulation1594 → q.bill = none) ∧
    (q.literalGrant ∧ q.regulation1594 → q.bill.map California.Sales.Receipt.netCents = some 0) ∧
    (q.bill.isSome → x.otherwiseTaxableOnlyThisExemptionClaimed ∨ q.literalGrant) := by
  simp only [resolveBoat] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases v : California.Sales.compute x.sale <;>
    simp only [Bind.bind,Except.bind,Pure.pure,v] at ok <;> try contradiction
  rw [←Except.ok.inj ok]
  dsimp only
  grind

def interstateShip (lease : Bool) (rentCents : Nat) : MarineSale :=
  ⟨⟨⟨2025,7,2⟩,.verifiedAllIn 82500,.retailSale,25000000,.ordinary,0⟩,true,
   ⟨lease,true,true,false,3100000,25000000,rentCents,25000000,false,false,0,false,0,100⟩,true,true⟩
def platform (hours : Nat) :=
  let p := interstateShip true 2500000
  {p with craft := {p.craft with hiredOffshoreFunctionalTime := hours}}
def offshoreFishing (receipts : Nat) (rebuts : Bool) :=
  let p := interstateShip false 0
  {p with craft := {p.craft with interstate := false,principalHireInterstateOrForeign := false,
                                 regularFishingPrincipalDeepSeaOutside := true,
                                 fishingReceiptsCents := receipts,fishingPresumptionRebutted := rebuts}}
end TaxLaw.JointCondition
