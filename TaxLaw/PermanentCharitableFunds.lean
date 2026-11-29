import TaxLaw.TrustAfterSeparation
namespace TaxLaw.FiduciaryLaw
open Lean
open California (Date)

/-- One gross income lot under §642(c)(2). The permanent-use
    input includes the remoteness test in Reg. §1.642(c)-2(d).
    Mental disability and rights to amend refer to the relevant
    jurisdiction's cutoff. §17736 changes 1969, not 1972. -/
def charityDate (ca : Bool) := if ca then 19701231 else 19691009

inductive Instrument642 where
  | estate
  | living (created funded : Date) (irrevocable170c disabledAfterCut : Bool)
  | will (signed death : Date)
      (republishedAfterCut canAmendAfterCut republishedBefore1972 disabledFrom1972 : Bool)
      (fundedUnderWill : Bool) (transferDate : Date)
  deriving Repr, FromJson, ToJson

def Instrument642.ordered : Instrument642 → Bool
  | .estate => true
  | .living c f .. => c.valid && f.valid && c.stamp ≤ f.stamp
  | .will s d _ _ _ _ fromWill f =>
      s.valid && d.valid && f.valid && s.stamp ≤ d.stamp && (!fromWill || d.stamp ≤ f.stamp)

structure Reserve where
  authority : Instrument642
  termsRequireSetAsideOutsideSubpartB : Bool
  permanentQualifiedUseUnderInstrument : Bool
  grossSoReserved : Nat
  deriving Repr, FromJson, ToJson

def originQualifies (ca : Bool) (s : Reserve) :=
  let cut := charityDate ca
  match s.authority with
  | .estate => true
  | .living c f charity disability =>
      s.termsRequireSetAsideOutsideSubpartB && c.stamp ≤ cut &&
        (charity || disability) && f.stamp < cut
  | .will signed died published change early disabled fromWill funded =>
      s.termsRequireSetAsideOutsideSubpartB && signed.stamp ≤ cut &&
        ((died.stamp < 19721009 && !published) || !change || (!early && disabled)) &&
        (fromWill || funded.stamp < cut)

def ReserveAllowed (ca : Bool) (s : Reserve) :=
  s.permanentQualifiedUseUnderInstrument ∧
    match s.authority with
    | .estate => True
    | .living t paid transfer unable =>
        t.stamp ≤ charityDate ca ∧ paid.stamp < charityDate ca ∧
        (transfer ∨ unable) ∧ s.termsRequireSetAsideOutsideSubpartB
    | .will t death republished changes earlier disabled will paid =>
        t.stamp ≤ charityDate ca ∧ (paid.stamp < charityDate ca ∨ will) ∧
        (¬changes ∨ (¬republished ∧ death.stamp < 19721009) ∨
          (disabled ∧ ¬earlier)) ∧ s.termsRequireSetAsideOutsideSubpartB

/-- The allowable set-aside before §681 and other disallowances. -/
def reserveForCharity (ca : Bool) (x : Reserve) : Option Nat :=
  if x.authority.ordered then
    some (if x.permanentQualifiedUseUnderInstrument && originQualifies ca x
          then x.grossSoReserved else 0)
  else none

theorem two_distinct_cutoffs (ca : Bool) (x : Reserve) (n : Nat) :
    reserveForCharity ca x = some n ↔ x.authority.ordered ∧
     (ReserveAllowed ca x → n=x.grossSoReserved) ∧ (¬ReserveAllowed ca x → n=0) := by
  have cond : (x.permanentQualifiedUseUnderInstrument && originQualifies ca x) ↔
      ReserveAllowed ca x := by
    cases h : x.authority <;> simp [ReserveAllowed,originQualifies,h] <;> grind
  simp [reserveForCharity,←cond];grind

def oldTrustAssets (d : Nat) : Reserve :=
  ⟨.living ⟨1969,1,1⟩ ⟨1970,12,d⟩ true false,true,true,50000⟩

theorem last_eligible_contribution :
  reserveForCharity false (oldTrustAssets 30)=some 0 ∧
  reserveForCharity true (oldTrustAssets 30)=some 50000 ∧
  reserveForCharity true (oldTrustAssets 31)=some 0 := by decide +kernel
end TaxLaw.FiduciaryLaw
