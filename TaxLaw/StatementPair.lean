import TaxLaw.StatementPenalty
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
def others : Article "US:6723" :=
 ⟨onFacts (fun unresolvedFailuresOneYear : Nat => min 100000 (50*unresolvedFailuresOneYear))⟩
def noCharge : Article "US:6724" :=
 ⟨onFacts (fun x : Bool × Bool × Bool × Bool × Bool =>
   let (reasonable,willful,solely6050S1MissingTIN,eligibleInstitution,validPerjuryCertification) := x
   (reasonable && !willful) || (solely6050S1MissingTIN && eligibleInstitution && validPerjuryCertification))⟩
def rolloverNotices : Article "CA:19183" :=
 ⟨onFacts (fun x : Nat × Nat =>
   let (failed402f,excusedWithoutWillful) := x
   min 5000 (10*(failed402f-excusedWithoutWillful)))⟩
structure Funds where
  start : Date
  requiredYear : Nat
  deficiencyDays6039KAfter6724 : Nat
  deliberateFailure : Bool
  assetsEnd : Nat
  indexInc : Nat
  indexDenom : Nat
def ix (q : Funds) (base step : Nat) :=
  if q.requiredYear ≤ 2025 then base else step*((base+base*q.indexInc/q.indexDenom)/step)
def fundFine (f : Funds) :=
  let mult := if f.deliberateFailure then 5 else 1
  let cap := if f.assetsEnd > ix f 10000000 10000 then 50000 else 10000
  if f.start.stamp ≤ 20250704 then 0 else
    min (ix f (mult*cap) 1000) (f.deficiencyDays6039KAfter6724*ix f (mult*500) 10)
def qualifiedZone : Article "US:6726" :=
  ⟨direct (fun f : Funds => f.indexDenom>0) fundFine⟩
theorem no_calendar_2025 (f : Funds) (e : f.start.stamp ≤ 20250704) :
    fundFine f = 0 := by simp [fundFine,e]
structure ReportingYear where
  agency : Annual
  recipients : Annual
  deriving Repr,ToJson,FromJson
structure AnnualFine where
  informationReturnPenaltyCents : Nat
  payeeStatementPenaltyCents : Nat
  totalCents : Nat
  deriving Repr,ToJson,DecidableEq
def doubled (q : ReportingYear) : Except String AnnualFine := do
  if !consistent q.agency || !consistent q.recipients ||
      q.agency.smallReceiptsRule != q.recipients.smallReceiptsRule then
    throw "Verify due year, TIN and exceptions, counts, correction categories, August timing and separately allocated allowances."
  let a := amountCents false q.agency
  let r := amountCents true q.recipients
  return ⟨a,r,a+r⟩
def twoCopies (taxError : Nat) (elect : Bool) : ReportingYear :=
  let bad := Fault.mk 10 false .other 40000 false true 10000 taxError elect .laterOrUncorrected 0
  let a := Annual.mk true 500 [bad] true
  ⟨a,a⟩
def deliberateSet (small : Bool) : ReportingYear :=
  let x := Fault.mk 30000 false .other 40000 false false 0 0 false .laterOrUncorrected 0
  let f := {x with count := 1, intentionalDisregard := true}
  ⟨⟨small,30001,[x,f],true⟩,⟨small,30001,[],true⟩⟩
end TaxLaw.Preparers
