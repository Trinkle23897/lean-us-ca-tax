import TaxLaw.PastCompliance
namespace TaxLaw.TaxableYear
open SourceReading Procedure Merchants Lean
structure Assessment where
  filed : Date
  npaMailed : Date
  normalLastDay : Date
  covered19755 : Bool
  notClosed20110801 : Bool
def alternativeYears (x : Assessment) :=
 if (⟨2011,8,1⟩ : Date).stamp≤x.npaMailed.stamp && x.notClosed20110801 then 12 else 8
def outsideDate (x : Assessment) :=
 let limit := months x.filed (alternativeYears x * 12)
 if x.covered19755 && x.filed.year ≥ 2000 && limit.stamp > x.normalLastDay.stamp
   then limit else x.normalLastDay
def longerAssessment : Article "CA:19755" := ⟨onFacts outsideDate⟩
theorem never_shorter (x : Assessment) : x.normalLastDay.stamp ≤ (outsideDate x).stamp := by
   unfold outsideDate
   simp only
   split <;> simp_all
   omega
structure Finding where
  shelterWithStatutoryStateSubstitution : Bool
  reportable6707A : Bool
  meets6664d3A : Bool
  listed6707A : Bool
  grossMisstatement : Bool
  subject19774 : Bool
  deriving Repr, ToJson, FromJson
def included (f : Finding) :=
   f.shelterWithStatutoryStateSubstitution || (f.reportable6707A && !f.meets6664d3A) ||
     f.listed6707A || f.grossMisstatement || f.subject19774
structure Correction where
  facts : Finding
  yearBegan : Nat
  includesOriginal18407Understatement : Bool
  amended : Option Date
  federalContact : Option Date
  stateContact : Option Date
  proposedIssued : Option Date
  principalOnCorrection : Nat
  totalPrincipalIfNPA : Nat
  statutoryInterestOnQualifyingCorrectionCents : Nat
  statutoryInterestOnApplicableProposedPortionCents : Nat
  adjustedAnnualBPForSeparatePreContactInterest : Nat
  versionsSeparateContactsInterestPeriodsPrincipalAllocationsAndDatesConfirmed : Bool
  deriving Repr,ToJson,FromJson
def earlier (a b : Date) : Bool := a.stamp < b.stamp
def reachedFirst (x : Correction) :=
  included x.facts && x.amended.any (fun a =>
    x.stateContact.any (fun c => earlier c a) && x.proposedIssued.all (earlier a))
def beforeBoth (x : Correction) :=
  x.yearBegan≥1999 && x.includesOriginal18407Understatement && x.amended.any (fun a =>
    earlier ⟨2004,4,15⟩ a && x.federalContact.all (earlier a) && x.stateContact.all (earlier a))
def halfPortion (x : Correction) := if reachedFirst x then x.principalOnCorrection else 0
def fullPortion (x : Correction) :=
  if x.stateContact.isSome && x.proposedIssued.isSome && included x.facts then
    x.totalPrincipalIfNPA - halfPortion x else 0
theorem excess_only (x : Correction) (c : reachedFirst x) (f : x.stateContact.isSome)
    (a : included x.facts) (n : x.proposedIssued.isSome) :
  halfPortion x + fullPortion x = max x.totalPrincipalIfNPA x.principalOnCorrection := by
  simp [fullPortion,halfPortion,c,f,a,n]
  omega
def penaltyHalfCents (x : Correction) :=
 (if halfPortion x > 0 then x.statutoryInterestOnQualifyingCorrectionCents else 0) +
 (if fullPortion x > 0 then 2*x.statutoryInterestOnApplicableProposedPortionCents else 0)
def specialRateTwiceBP (x : Correction) :=
 if beforeBoth x then some (3*x.adjustedAnnualBPForSeparatePreContactInterest) else none
def interestPenalty : Article "CA:19777" := ⟨direct (fun x : Correction => included x.facts) penaltyHalfCents⟩
def distinctRate : Article "CA:19778" := ⟨onFacts specialRateTwiceBP⟩
structure Amounts where
  baseSubjectToHalfInterestPenalty : Nat
  baseSubjectToWholeInterestPenalty : Nat
  extraPenaltyHalfCents : Nat
  section19778AnnualRateTwiceBP : Option Nat
  deriving Repr,ToJson,DecidableEq
def exposure (x : Correction) : Except String Amounts := do
  let dates := [x.amended,x.stateContact,x.federalContact,x.proposedIssued].filterMap id
  if !x.versionsSeparateContactsInterestPeriodsPrincipalAllocationsAndDatesConfirmed ||
     x.yearBegan<2012 || x.yearBegan>2025 || dates.isEmpty || !dates.all (·.valid2025) ||
     dates.eraseDups.length != dates.length ||
     (x.amended.isNone && x.principalOnCorrection>0) ||
     (x.proposedIssued.isNone && x.totalPrincipalIfNPA>0) ||
     (x.stateContact.any (fun c => x.proposedIssued.any (fun d => earlier d c))) ||
     (halfPortion x==0 && x.statutoryInterestOnQualifyingCorrectionCents>0) ||
     (fullPortion x==0 && x.statutoryInterestOnApplicableProposedPortionCents>0) then
     throw "Require separate attributable amounts, independently computed 19101 interest and distinct 2025 events."
  return ⟨halfPortion x,fullPortion x,penaltyHalfCents x,specialRateTwiceBP x⟩
def reviewed (beforeFTB irsFirst : Bool) : Correction :=
 ⟨⟨false,true,false,true,false,false⟩,2023,true,some ⟨2025,5,8⟩,
   if irsFirst then some ⟨2025,4,9⟩ else none,
   if beforeFTB then none else some ⟨2025,3,4⟩,
   if beforeFTB then none else some ⟨2025,8,19⟩,
   12000,if beforeFTB then 0 else 14000,
   if beforeFTB then 0 else 87144,if beforeFTB then 0 else 19066,800,true⟩
end TaxLaw.TaxableYear
