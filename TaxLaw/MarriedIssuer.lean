import TaxLaw.OneIssuer
namespace TaxLaw.Norms
open Lean
structure Cohort where
  taxpayer : Personal.Input
  otherSeparateReturn : Option Personal.Input
  previousEligibleGainUsed : PastUse
  dispositions : List OneSale
  oneIssuerAllDispositionsAndPriorUsesOfThisCoupleVerified : Bool
  deriving Repr,ToJson,FromJson

structure CohortReturn where
  priorHalfDollars : Nat
  totals : Pool
  limitHalfDollars : Nat
  taken : Nat
  nextOwnHalfDollars : Nat
  nextSpouseHalfDollars : Nat
  income : Personal.Output
  spouseOnly : Option Personal.Output
  combined : Int
  deriving Repr,ToJson

def sameCompany (q : Cohort) : Except String CohortReturn := do
  let status := q.taxpayer.base.household.filing
  let ids := q.dispositions.map OneSale.lot
  if !q.oneIssuerAllDispositionsAndPriorUsesOfThisCoupleVerified ||
      (status != .mfs && status != .mfj) || ids.isEmpty || ids.eraseDups != ids then
    throw "Establish §7703 status, ownership, wage and community allocation, identity, basis and completeness of this issuer's history"
  let separate := status == .mfs
  let totals ← q.dispositions.foldlM examineLot ⟨0,0,0⟩
  let prev := q.previousEligibleGainUsed
  let u := excluded2 totals prev separate
  if u%2 ≠ 0 then throw "Exact half-dollar claim requires form-level rounding"
  let used := u/2
  let old := beforeUse2 prev separate
  let future := afterUse prev separate used
  if separate != q.otherSeparateReturn.isSome then
    throw "Provide a coordinated second separate return only when filing separately"
  let other ← q.otherSeparateReturn.mapM fun other => do
    if !Markets.supported other || !q.taxpayer.base.federalItemize.isSome ||
        !q.taxpayer.base.californiaItemize.isSome then
      throw "Review deduction elections on both returns and establish the other spouse has no sales from this issuer"
    let (_,result) ← Personal.separatePair q.taxpayer other
    pure result
  let r ← Markets.passive q.taxpayer (issuerBooks totals used)
  return ⟨old,totals,cap2025x2 separate old totals.qualifiedBasis,used,
    ownUse2 future,spouseUse2 future,r,other,r.netTax + (other.map (·.netTax)).getD 0⟩

-- Post-community-allocation separate earnings and separately
-- owned capital assets. Both spouses use the standard deductions.
-- In 2024 the couple used 9.6m of eligible gain for this issuer.
def startupLot (n basis extra gain : Nat) : OneSale :=
  let s := Cases.startup ⟨2016+n,3,2⟩
  ⟨n,{s with gain,issueBasisForLimit := basis,groupImmediatelyAfter := 1000000+basis},
     extra,basis+extra+gain⟩
def marriedShares (separate : Bool) (opening := 9600000) : Cohort :=
  let t := Cases.baseline
  let h := {t.base.household with
    filing := if separate then .mfs else .mfj,spouse := if separate then none else some ⟨39,false⟩,
    wages := if separate then 120000 else 240000,wagesSpouse := if separate then 0 else 120000}
  let x := {t with base := {t.base with household := h, federalItemize := some false,californiaItemize := some false}}
  let y := {x with base := {x.base with household := {h with head := ⟨39,false⟩}}}
  ⟨x,if separate then some y else none,nextJoint ⟨0,0,0⟩ opening,[startupLot 1 10000 0 180000,startupLot 2 15000 30000 220000],true⟩

theorem calendar_example :
    let lots := (marriedShares true).dispositions
    let p := lots.foldl (fun total x => includeLot total x true) {totalGains:=0,qualifiedGain:=0,qualifiedBasis:=0}
    let prev := (marriedShares true).previousEligibleGainUsed
    excluded2 p prev true = 500000 ∧ excluded2 p prev false = 800000 ∧
      excluded2 p (nextJoint ⟨0,0,0⟩ 9300001) true = 699999 :=
  by decide +kernel
end TaxLaw.Norms
