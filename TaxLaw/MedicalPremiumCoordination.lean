import TaxLaw.HealthDeductionsByMonth
import TaxLaw.ExemptionComponents

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

-- One person/age cap for all long-term care policies. Premiums are net
-- of premium tax credits, reimbursements, and other tax-free payments.
def carePremiumCap (year age : Nat) : Option Nat :=
  let i := if age≤40 then 0 else if age≤50 then 1 else if age≤60 then 2 else if age≤70 then 3 else 4
  match year with
  | 2025 => [480,900,1800,4810,6020][i]?
  | 2026 => [500,930,1860,4960,6200][i]?
  | _ => none

inductive MedicalRelation where
  | self | spouse | dependent | additionalChild | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure InsuredMember where
  who : MedicalRelation
  age : Nat
  medicalByMonth : List Nat
  longTermByMonth : List Nat
  additionallyEligible213 : Bool
  deriving Repr, ToJson, FromJson

structure PolicyLedger where
  year : Nat
  supportingTrade401c : Bool
  deemedPartner1372 : Bool
  supportingEarnedOrSWages3121 : Nat
  monthsSubsidizedMedical : List Bool
  monthsSubsidizedLongTerm : List Bool
  personsInAllocationOrder : List InsuredMember
  deriving Repr, ToJson, FromJson

def coveredUnder162 (p : InsuredMember) :=
  p.who != .other && (p.who != .additionalChild || p.age<27)

def tradePremiums (l : PolicyLedger) (p : InsuredMember) :=
  let pay := AnnualTaxLaw.unsubsidized (p.medicalByMonth.zip l.monthsSubsidizedMedical)
  let long := AnnualTaxLaw.unsubsidized (p.longTermByMonth.zip l.monthsSubsidizedLongTerm)
  (pay,min long ((carePremiumCap l.year p.age).getD 0))

def eligibleSEHI (l : PolicyLedger) (p : InsuredMember) :=
  let (m,c) := tradePremiums l p
  if coveredUnder162 p && (l.supportingTrade401c || l.deemedPartner1372) then m+c else 0

def totalMedicalPremium (y : Nat) (p : InsuredMember) :=
  p.medicalByMonth.sum+min p.longTermByMonth.sum ((carePremiumCap y p.age).getD 0)

def assignPremiums (l : PolicyLedger) (left : Nat) : List InsuredMember → Nat × Nat
  | [] => (0,0)
  | p::rest =>
    let used := min left (eligibleSEHI l p)
    let other := if p.who== .self || p.who== .spouse || p.who== .dependent || p.additionallyEligible213
      then totalMedicalPremium l.year p-used else 0
    let (own,itemized) := assignPremiums l (left-used) rest
    (used+own,other+itemized)

def medicalPremiums (l : PolicyLedger) :=
  if (carePremiumCap l.year 0).isNone || l.monthsSubsidizedMedical.length != 12 ||
    l.monthsSubsidizedLongTerm.length != 12 ||
    !l.personsInAllocationOrder.all (fun p => p.medicalByMonth.length==12 && p.longTermByMonth.length==12)
  then none else some (assignPremiums l l.supportingEarnedOrSWages3121 l.personsInAllocationOrder)

theorem traded_health_limit (l : PolicyLedger) (people : List InsuredMember) (left : Nat) :
    (assignPremiums l left people).1 ≤ left := by
  induction people generalizing left with
  | nil => simp [assignPremiums]
  | cons p ps ih =>
    have hx := ih (left - min left (eligibleSEHI l p))
    simp only [assignPremiums]
    omega

def premiums162 (l : PolicyLedger) : List EstimateLine :=
  let a := medicalPremiums l
  let known := a.isSome
  let people := l.personsInAllocationOrder
  let group := fun k => baseLine known ((people.filter (fun m => m.who==k)).map (eligibleSEHI l)).sum
  let count := fun (xs : List Bool) => numbers known (xs.filter id).length
  [knownDollars (a.map Prod.fst) ++ missingEstimate (!known) "Check year and monthly premiums.",
   group .self,group .spouse,group .dependent,group .additionalChild,
   baseLine known l.supportingEarnedOrSWages3121,taxLine known "Test subsidized plans each month by type.",
   count l.monthsSubsidizedLongTerm,count l.monthsSubsidizedMedical,
   baseLine known ((people.filter coveredUnder162).map (fun p => (tradePremiums l p).2)).sum,
   knownDollars (a.map Prod.snd),taxLine known "Ignore deduction for §1402.",
   metTest l.deemedPartner1372,baseLine (known && l.deemedPartner1372) l.supportingEarnedOrSWages3121,
   taxLine l.deemedPartner1372 "Apply S corporation adjustments."]

def splitPremium (y : Nat) : PolicyLedger :=
  ⟨y,true,false,3900,List.replicate 6 false ++ List.replicate 6 true,List.replicate 12 false,
    [⟨.self,50,List.replicate 12 500,List.replicate 12 100,false⟩]⟩

theorem excess_to_schedule_a :
    medicalPremiums (splitPremium 2025)=some (3900,3000) ∧
    medicalPremiums (splitPremium 2026)=some (3900,3030) := by decide

end TaxLaw.IncomeDeductionsLaw
