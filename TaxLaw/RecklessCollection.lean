import TaxLaw.AgencyProtections
namespace TaxLaw.SharedRemedies
open SourceReading Procedure Merchants Lean
structure WorkMinutes where
 billedRateCents : Nat
 prevailingMarketRateCents : Nat
 minutes : Nat
 deriving ToJson,FromJson,Repr
def reasonable60 (rate : Nat) (i : WorkMinutes) :=
 min rate (min i.billedRateCents i.prevailingMarketRateCents) * i.minutes
theorem bound_by_hours (r : Nat) (x : WorkMinutes) :
 reasonable60 r x ≤ r*x.minutes := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
structure Injury where
 aggrievedByRecklessDisregard : Bool
 timingAndJurisdictionChecked : Bool
 liabilityFound : Bool
 monetaryLoss : Nat
 negligenceReduction : Nat
 justifiedHigherHourly : Option Nat
 highestExpertPaidByState : Nat
 attorneySessions : List WorkMinutes
 expertSessions : List WorkMinutes
 reasonableCourtCosts : Nat
 studyNecessary : Bool
 reasonableStudy : Nat
 frivolousFinding : Bool
 deriving Repr,ToJson,FromJson
def lawyerCap (e : Injury) := max 7500 (e.justifiedHigherHourly.getD 7500)
structure Damages where
 maySue : Bool
 entitled : Bool
 lawyerCost60 : Nat
 expertCost60 : Nat
 maximum60 : Nat
 possiblePenaltyCents : Nat
 deriving DecidableEq,Repr,ToJson
def damages (e : Injury) : Damages :=
 let sue := e.aggrievedByRecklessDisregard && e.timingAndJurisdictionChecked
 let liable := sue && e.liabilityFound
 let lawyers := (e.attorneySessions.map (reasonable60 (lawyerCap e))).sum
 let experts := (e.expertSessions.map (reasonable60 e.highestExpertPaidByState)).sum
 let full := e.monetaryLoss-e.negligenceReduction+e.reasonableCourtCosts+
   (if e.studyNecessary then e.reasonableStudy else 0)
 ⟨sue,liable,lawyers,experts,if liable then 60*full+lawyers+experts else 0,
   if e.frivolousFinding then 1000000 else 0⟩
def recklessCase (e : Injury) : Except String Damages :=
 if !e.timingAndJurisdictionChecked || e.negligenceReduction>e.monetaryLoss ||
   e.justifiedHigherHourly.any (· ≤ 7500) || (e.liabilityFound && !e.aggrievedByRecklessDisregard)
 then .error "Verify standing, court, direct losses, allowed costs, reductions and any enhanced rate."
 else .ok (damages e)
theorem no_liability (e : Injury) (h : e.liabilityFound=false) :
 (damages e).maximum60=0 := by simp [damages,h]
theorem no_increase_without_justification (e : Injury) (x : WorkMinutes)
 (h : e.justifiedHigherHourly=none) :
 reasonable60 (lawyerCap e) x≤7500*x.minutes := by
 simpa [lawyerCap,h] using bound_by_hours 7500 x
def civilRemedy_30459_7 : Article "CA:30459.7" :=
  ⟨onFacts recklessCase⟩
def civilRemedy_32476 : Article "CA:32476" :=
  ⟨onFacts recklessCase⟩
def civilRemedy_40216 : Article "CA:40216" :=
  ⟨onFacts recklessCase⟩
def civilRemedy_41176 : Article "CA:41176" :=
  ⟨onFacts recklessCase⟩
def civilRemedy_43527 : Article "CA:43527" :=
  ⟨onFacts recklessCase⟩
def civilRemedy_45872 : Article "CA:45872" :=
  ⟨onFacts recklessCase⟩
def civilRemedy_46627 : Article "CA:46627" :=
  ⟨onFacts recklessCase⟩
def civilRemedy_50156_16 : Article "CA:50156.16" :=
  ⟨onFacts recklessCase⟩
def civilRemedy_55337 : Article "CA:55337" :=
  ⟨onFacts recklessCase⟩
def civilRemedy_60635 : Article "CA:60635" :=
  ⟨onFacts recklessCase⟩
def civilRemedy_8277 : Article "CA:8277" :=
  ⟨onFacts recklessCase⟩
def civilRemedy_9277 : Article "CA:9277" :=
  ⟨onFacts recklessCase⟩
def counsel (enhanced found : Bool) : Injury :=
 ⟨true,true,found,500000,100000,if enhanced then some 30000 else none,21000,
 [⟨32000,25000,150⟩],[⟨38000,36000,30⟩],3000,false,12000,false⟩
end TaxLaw.SharedRemedies
