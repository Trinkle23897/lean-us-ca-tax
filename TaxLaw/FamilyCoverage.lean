import TaxLaw.MandateBenefits
namespace TaxLaw.Mandated
open SourceReading Procedure Merchants Lean
open California.Admin
structure Effects where
  householdIncomeDollars : Int
  grossLimit : Nat
  householdsIncomeExemption : Bool
  gapsBeforeHouseholdExemption : List PersonalGap
  bronzeMaximumHere : Nat
  federalIncomeReturnNet : Int
  californiaIncomeReturnNet : Int
  usMandate : Nat
  ca3853Mandate : Nat
  bothIncludingMandate : Int
  deriving Repr,DecidableEq,ToJson
def includeCoverage (x : Coverage) : Except String Effects := do
  let a := x.beforeOtherCharges
  let h := a.base.household
  let m := x.membersHeadSpouseThenDependents
  let mandatory := 1+h.spouse.toList.length
  let list := ages a
  if !x.allOtherExemptionsOwnershipAndGapsIncludingYearBoundariesResolved ||
      !(h.filing==.single || h.filing==.mfj || h.filing==.hoh) ||
      (h.filing==.mfj)!=h.spouse.isSome || h.canBeClaimedAsDependent || a.base.california.spouseDependent ||
      a.base.california.residence.source?.isSome || m.length != list.length ||
      !((list.zip m).all (fun (n,s) => fit n s)) ||
      (m.take mandatory).any (fun k => k.incomeIncludedWhenDependentRequiredToFile.isSome) then
    throw "Single, joint or household CA resident. Confirm applicable household, gap breaks, all exemptions, costs and ages."
  let seniors := ((list.take mandatory).filter (·≥65)).length
  let some threshold := filingThresholds h.filing seniors h.dependents.length none | throw "Filing thresholds unresolved."
  let r ← Personal.calculate a
  let hh := householdIncome r.california.worldAGI x
  let facts := m.map (gaps (hh+x.salaryReductionExcludedFromIncome).toNat)
  let months := monthStates facts
  let exempt := exemptIncome x.ownOrJointGrossForChart hh.toNat threshold || hh.toNat ≤ threshold.1
  let some initial := mandatePenalty hh.toNat threshold.1 months | throw "Incomplete months."
  let u := federal2025 list.length (hh.toNat-threshold.1) (bronzeCap months)
  let c := if exempt then 0 else initial-u
  let fed := r.federal.line.netTax
  let ca := r.california.netTax
  return ⟨hh,threshold.1,exempt,facts,bronzeCap months,fed,ca,u,c,fed+ca+u+c⟩
def alone (missing : List Nat) (prior : Nat) (premium : Option Nat) : Coverage :=
  let r := Cases.baseline
  let m := (List.range 12).map (fun i => Month.mk (!(missing.contains (i+1))) false premium)
  ⟨r,100000,0,0,[⟨none,prior,1,m⟩],true⟩
def allMonths := (List.range 12).map (·+1)
def entireYear (fee : Nat) := alone allMonths 0 (some fee)
def teen (first : Nat) : Coverage :=
  let x := alone [] 0 none
  let r := x.beforeOtherCharges
  let h := {r.base.household with wages := 49000,dependents := [{age := 18}]}
  let child : Spent := ⟨none,0,first,List.replicate 12 ⟨false,false,none⟩⟩
  {x with beforeOtherCharges := {r with base := {r.base with household := h}},
          ownOrJointGrossForChart := 49000, membersHeadSpouseThenDependents := x.membersHeadSpouseThenDependents++[child]}
end TaxLaw.Mandated
