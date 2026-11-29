import TaxLaw.CollectorBooks
namespace TaxLaw.BillPayment
open SourceReading Procedure Merchants Lean
structure Replicate where
 paidSameSpecificTax : Bool
 originalIrrevocable : Option Date
 replicateFinal : Option Date
 priorControllerPayment2514 : Bool
 exemptFromInterest : Bool
 duplicatePaidCents : Nat
 verifiedCountyPoolBP : Nat
 ordinary365DayCountVerified : Bool
 returnedDay : Date
 deriving Repr,ToJson,FromJson
structure ReturnItem where
 returnBy : Date
 dueToClaimantInstead : Bool
 principalCents : Nat
 daysForInterest : Nat
 interestCents : Nat
 deriving Repr,ToJson,DecidableEq
def interestAmount (cents bp days : Nat) :=
 let n := cents*max 300 bp*days
 if n<1000*3650000 then 0 else (n+1825000)/3650000
theorem interest_floor (p b d : Nat) :
 interestAmount p b d = 0 ∨ 1000≤interestAmount p b d := by
 unfold interestAmount
 dsimp only
 split <;> omega
def replicated (x : Replicate) : Except String ReturnItem := do
 let some first := x.originalIrrevocable | throw "前款仍可能退票或撤销"
 let some second := x.replicateFinal | throw "复付款尚未结清"
 if !x.paidSameSpecificTax || !x.ordinary365DayCountVerified ||
 !first.valid || !second.valid || !x.returnedDay.valid ||
 first.stamp>x.returnedDay.stamp || second.stamp>x.returnedDay.stamp then
  throw "核对同一税期、结清日及利息的起算与计日口径"
 let initial := California.Statute.plusDays 60 first
 let elapsed := civilDay x.returnedDay - (civilDay second+60)
 let amount := if x.exemptFromInterest then 0 else
   interestAmount x.duplicatePaidCents x.verifiedCountyPoolBP elapsed
 return ⟨initial,x.priorControllerPayment2514,x.duplicatePaidCents,elapsed,amount⟩
def repeated (dollars : Nat) : Replicate :=
 ⟨true,some ⟨2025,4,10⟩,some ⟨2025,4,10⟩,false,false,dollars*100,365,true,⟨2025,6,19⟩⟩
def retentionBurden : Article "CA:2780" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (replicated,overTwoMonths) := q
    replicated && overTwoMonths)⟩
def identity : Article "CA:2780.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (onBehalf,earmarked,paidSameTax,_equalAmount) := q
    onBehalf && earmarked && paidSameTax)⟩
def replicatedReturn : Article "CA:2781" :=
  ⟨onFacts replicated⟩
def ownershipDirection : Article "CA:2781.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (ownerWrittenCertified,certifiedInstrument,knownNonowner,current,delinquent) := q
    ownerWrittenCertified && certifiedInstrument && knownNonowner && current && !delinquent)⟩
def interest : Article "CA:2782" :=
  ⟨onFacts (fun x : Replicate => (replicated x).map (·.interestCents))⟩
def wrongStub : Article "CA:2783" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (wrongInstruction,noDirection,reasonable) := q
    (wrongInstruction || noDirection) && reasonable)⟩
end TaxLaw.BillPayment
