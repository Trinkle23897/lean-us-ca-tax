import TaxLaw.PreviousEarnings
namespace TaxLaw.Overseas
open Lean SourceReading

-- Isolated §962 block, one subpart F basket plus §951A.
-- The corresponding §904 limits are inputs from 1118, not cross-credited.
structure IndividualElection where
  usIndividualShareholder : Bool
  timelyAnnualAllCFCs : Bool
  revokedWithConsent : Bool
  subpart : Nat
  subpartAllocatedForeignTax : Nat
  tested : List Tested
  capF : Nat
  capG : Nat
  laterFromThisPool : Nat
  deriving Repr, ToJson, FromJson
def chosen962 (x : IndividualElection) :=
  x.usIndividualShareholder && x.timelyAnnualAllCFCs && !x.revokedWithConsent
structure ElectedTax where
  attributed : Nat
  grossUp : Nat
  qualifiedDeduction : Nat
  beforeCredits : Nat
  creditF : Nat
  creditG : Nat
  chapterTax : Nat
  basisAddedIfPaid : Nat
  firstLaterExcludedIfPaid : Nat
  firstLaterTaxableIfPaid : Nat
  deriving DecidableEq, Repr, ToJson
/-- All tax is paid before earnings from this one annual election
    pool are paid out. No interleaved §962/§959 pools or FX differences. -/
def tentative (x : IndividualElection) : ElectedTax :=
  let y := deemed true (aggregate x.tested)
  let a := x.subpart+y.inclusion
  let up := x.subpartAllocatedForeignTax+y.gross
  let ded := (DRD.initial250 ⟨0,0,0,y.inclusion,y.gross,↑(a+up)⟩).giltiDeduction
  let tax := DRD.ratio 21 100 (a+up-ded)
  let f := min x.capF x.subpartAllocatedForeignTax
  let g := min x.capG y.creditBeforeLimit
  let t := tax-f-g
  let add := basisIncrease a (some t)
  ⟨a,up,ded,tax,f,g,t,add,min add x.laterFromThisPool,x.laterFromThisPool-add⟩
def electedBlock (x : IndividualElection) : Except String ElectedTax := do
  if !chosen962 x then throw "Require a §962 election by an individual US shareholder for all CFCs this year."
  let t := tentative x
  if t.creditF+t.creditG > t.beforeCredits || x.laterFromThisPool > t.attributed ||
     (x.subpart == 0 && x.subpartAllocatedForeignTax != 0) then
     throw "Independently verify §904 category limits and allocations, and a first payment from this one CFC annual pool only."
  return t
def individualCompanyRate : Article "US:962" := ⟨direct chosen962 electedBlock⟩
theorem paid_caps_basis (x : IndividualElection) :
    let t := tentative x
    t.firstLaterExcludedIfPaid + t.firstLaterTaxableIfPaid = x.laterFromThisPool ∧
    t.basisAddedIfPaid ≤ t.attributed ∧ t.firstLaterExcludedIfPaid ≤ t.chapterTax := by
  simp only [tentative,basisIncrease,Option.getD_some]; omega
def chooseTax (paid : Nat) : IndividualElection :=
  ⟨true,true,false,25000,3000,[⟨100000,300000,13000,3000,paid⟩],5880,8400+DRD.ratio 84 1000 paid,20000⟩
end TaxLaw.Overseas
