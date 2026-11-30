import TaxLaw.HealthContribution
namespace TaxLaw.ExclusionLaw
open Lean
-- §106(e) historical direct distributions, P.L. 109-432 §302(c)(1).
-- Earliest ineligible month from contribution through the end
-- of the twelfth following month. Calendar-year taxpayer.
structure EarlyHSA where
  healthFSAorHRAFirstDistributionByEmployerDirectlyToHSA : Bool
  contribution : California.Date
  balanceSep212006 : Nat
  balanceAtTransfer : Nat
  amount : Nat
  firstIneligibleFromMonthOfContribution : Option California.Date
  deathOrDisabled72m7 : Bool
  offeredToEveryCoveredEligibleOnEmployerHDHP : Bool
  deriving Repr, ToJson, FromJson
structure HSACharge where
  protectedPlanClassificationAndRollover223f5 : Nat
  inclusionYear : Option Nat
  includedDollars : Nat
  penaltyCents : Nat
  violates4980G : Bool
  deriving Repr, ToJson, DecidableEq
def monthOf (d : California.Date) := 12*d.year+d.month
def qualifiedPayment (s : EarlyHSA) :=
 s.healthFSAorHRAFirstDistributionByEmployerDirectlyToHSA &&
  s.contribution.valid && 20061220≤s.contribution.stamp && s.contribution.year<2012 &&
  0<s.amount && s.amount≤min s.balanceAtTransfer s.balanceSep212006 &&
  s.firstIneligibleFromMonthOfContribution.all (fun d=>d.valid && monthOf s.contribution≤monthOf d)
def testHSA (s : EarlyHSA) : Option HSACharge :=
 if !qualifiedPayment s then none else
 let lostAt := s.firstIneligibleFromMonthOfContribution.bind fun d =>
   if !s.deathOrDisabled72m7 && monthOf d≤monthOf s.contribution+12 then some d.year else none
 let v:=if lostAt.isSome then s.amount else 0
 some ⟨s.amount,lostAt,v,10*v,!s.offeredToEveryCoveredEligibleOnEmployerHDHP⟩
def LossByYear (s : EarlyHSA) (v : HSACharge) : Prop :=
 qualifiedPayment s ∧
 (match s.firstIneligibleFromMonthOfContribution with
 | some d =>
   if monthOf d-monthOf s.contribution>12 ∨ s.deathOrDisabled72m7
     then v.inclusionYear=none else v.inclusionYear=some d.year
 | none => v.inclusionYear=none) ∧
 v.protectedPlanClassificationAndRollover223f5=s.amount ∧
 (if v.inclusionYear.isNone then v.includedDollars=0 else v.includedDollars=s.amount) ∧
 v.penaltyCents*10=v.includedDollars*100 ∧
 (v.violates4980G ↔ ¬s.offeredToEveryCoveredEligibleOnEmployerHDHP)
theorem thirteen_months (x : EarlyHSA) (v : HSACharge) :
 testHSA x=some v ↔ LossByYear x v := by
 rcases v with ⟨a,b,c,d,e⟩
 cases i : x.firstIneligibleFromMonthOfContribution <;>
   simp [testHSA,LossByYear,i,sameAnswer e] <;> grind
def mustStayEligible (m : Nat) : EarlyHSA :=
 ⟨true,⟨2011,5,5⟩,3200,1400,1400,some ⟨2012,m,31⟩,false,true⟩
end TaxLaw.ExclusionLaw
