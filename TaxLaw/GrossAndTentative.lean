import TaxLaw.PhaseAndSeparateReturns
namespace TaxLaw.MinimumLaw
open Lean
open Alt (Taxpayer Assessment tentativeUS baseline additional55 in55)
open TaxCode.Forms.ScheduleD (Inputs)
deriving instance ToJson,FromJson for Inputs
deriving instance Repr,ToJson,FromJson for Taxpayer
deriving instance Repr,ToJson,FromJson for Assessment

structure BaseAmounts where
 tentative : Nat
 comparativeRegular : Nat
 additionalTax : Nat
 deriving Repr,DecidableEq,ToJson
def comparison (t r : Nat) : BaseAmounts := ⟨t,r,t-r⟩
def Difference (t r : Nat) (v : BaseAmounts) :=
 v.tentative=t ∧ v.comparativeRegular=r ∧ v.additionalTax+r=max r t ∧
 (v.additionalTax>0 ↔ r<t)
theorem amount_not_twice (t r : Nat) (v : BaseAmounts) :
 comparison t r=v ↔ Difference t r v := by cases v;simp [comparison,Difference];omega
def credible (x : Assessment) :=
 in55 x && x.excluded45_49_50_42+x.foreign27≤x.grossRegular26WithoutAveraging
def allOf55 (x : Assessment) : Option BaseAmounts :=
 if credible x then some (comparison (tentativeUS x) (baseline x)) else none
theorem excess_only (x : Assessment) (v : BaseAmounts) :
 allOf55 x=some v ↔ credible x ∧ Difference (tentativeUS x) (baseline x) v := by
 simp [allOf55,amount_not_twice]
def onlyGain (taxable gains : Int) : Inputs := ⟨.single,taxable,0,gains,0,0⟩
def isoAssessment (w increase : Nat) : Assessment :=
 let inputs:= onlyGain ((w:Int)-15750) 0
 ⟨.individual (w+increase) 0 inputs inputs,(Capital.regular inputs).toNat,0,0,0⟩
/-- In the absence of §911 stacking, the §55(b)(3) test uses
    capital-gain worksheets with *two* bases. Units 1/1600 dollar. -/
def gainOrOrdinary (z : Int × Inputs × Inputs) : Option (Int × Int) :=
 let (amti,r,a):=z
 if r.filing != a.filing then none else
 let t:=TaxCode.Individual.C.taxableExcessQ r.filing amti
 some (TaxCode.Individual.C.rate2628 r.filing t,Capital.tentativeQ t r a)
theorem gain_is_a_ceiling (z : Int × Inputs × Inputs) (v : Int × Int) :
 let (amti,r,a):=z
 let te:=TaxCode.Individual.C.taxableExcessQ r.filing amti
 let b:=Capital.bands te r a
 let t:=TaxCode.Individual.C.rate2628 r.filing b.ordinary+15*b.fifteen+20*b.twenty+25*b.twentyFive
 gainOrOrdinary z=some v ↔ r.filing=a.filing ∧ v.1=TaxCode.Individual.C.rate2628 r.filing te ∧
                       v.2≤v.1 ∧ v.2≤t ∧ (v.2=t ∨ v.2=v.1) := by
 obtain ⟨a,r,b⟩:=z;cases v
 simp only [gainOrOrdinary,Capital.tentativeQ]
 grind
/-- A resident's amounts before the separate-return increase.
    State income, including adjusted capital gains, has one rate. -/
structure ResidentBasis where
  filing : TaxCode.Individual.Filing
  amtiBeforeCapitalIncome : Int
  taxableCapitalIncome : Int
  limitedChildEarnings : Option Nat
  deriving Repr, ToJson, FromJson

def totalAMTI (p : ResidentBasis) :=
  California.fullAMTI p.filing (p.amtiBeforeCapitalIncome+p.taxableCapitalIncome)

def residentTMT (p : ResidentBasis) :=
  California.tentative p.filing (totalAMTI p) p.limitedChildEarnings

theorem same_state_rate (p : ResidentBasis) (v : Int) :
    let whole := totalAMTI p
    let exempt := California.amtExemption p.filing whole p.limitedChildEarnings
    some (residentTMT p) = some v ↔
    100*v ≤ 7*max 0 (whole-exempt)+50 ∧ 7*max 0 (whole-exempt)+50 < 100*(v+1) := by
  simp only [residentTMT, California.tentative, California.pos, California.percent,
             California.nearest, Option.some.injEq]
  omega

theorem same_total_with_gains (p : ResidentBasis) (k : Int) :
    residentTMT {p with amtiBeforeCapitalIncome := p.amtiBeforeCapitalIncome-k,
                        taxableCapitalIncome := p.taxableCapitalIncome+k} = residentTMT p := by
  have s : p.amtiBeforeCapitalIncome - k + (p.taxableCapitalIncome + k) =
      p.amtiBeforeCapitalIncome + p.taxableCapitalIncome := by omega
  simp only [residentTMT,totalAMTI,s]
end TaxLaw.MinimumLaw
