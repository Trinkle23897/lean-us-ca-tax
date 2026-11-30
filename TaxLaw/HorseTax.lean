import TaxLaw.HorseScope
namespace TaxLaw.SpecialAssets
open SourceReading Procedure Merchants Lean
def ageRow (age young old : Nat) := if age ≤ 12 then young else old
def studRate (age feeDollars : Nat) :=
 let pair := ageRow age
 if feeDollars≥10000 then pair 1000 650
 else if feeDollars≥7500 then pair 750 500
 else if feeDollars≥5000 then pair 500 330
 else if feeDollars≥3000 then pair 300 200
 else if feeDollars≥1500 then pair 150 100
 else if feeDollars≥1000 then pair 100 65
 else pair 75 50
def broodRate (age daysLived : Nat) (won producedWinner : Bool) :=
 let pair := ageRow age
 if producedWinner || (won && daysLived≥3) then pair 75 50
 else if daysLived≥3 then pair 40 28
 else if won then pair 35 25 else pair 20 12
def activeRate (earnedDollars : Nat) :=
 if earnedDollars≥100000 then 150
 else if earnedDollars≥50000 then 100
 else if earnedDollars≥25000 then 60 else 40
theorem older_stud (fee : Nat) : studRate 13 fee < studRate 12 fee := by
 unfold studRate ageRow
 grind
structure Horse where
 history : History
 classificationVerified : Bool
 differentMaresForRacing : Nat
 priorStudFeesCents : List Nat
 broodmare : Bool
 longestPriorFoalLifeDays : Nat
 wonStakes : Bool
 bredWinner : Bool
 stakesDam : Bool
 grossPriorRacingCents : Nat
 deriving ToJson,FromJson,Repr
def breedingTax (a : Horse) :=
 let age := a.history.ageJanuary
 if a.differentMaresForRacing≥3 then studRate age (peak a.priorStudFeesCents / 100)
 else if a.broodmare then broodRate age a.longestPriorFoalLifeDays a.wonStakes a.bredWinner
 else 0
def racingTax (a : Horse) :=
 if a.history.enteredLastYear then activeRate (a.grossPriorRacingCents/100)
 else if a.broodmare || a.differentMaresForRacing≥3 then 0
 else if youngStakes a.history.ageJanuary a.stakesDam then 35 else 20
structure HorseResult where
 route : TaxSystem
 home : Base
 breedingDollars : Option Nat
 racingOrOtherDollars : Option Nat
 taxDollars : Option Nat
 deriving ToJson,Repr,DecidableEq
def amountHorse (a : Horse) : HorseResult :=
 let k := system a.history
 let home := domicile a.history
 if k == .inLieu then
   let b := breedingTax a
   let r := racingTax a
   ⟨k,home,some b,some r,some (max b r)⟩
 else ⟨k,home,none,none,if k == .exemptBoth then some 0 else none⟩
theorem overlapping_one_charge (a : Horse) (h : system a.history=.inLieu) :
 let k := (amountHorse a).taxDollars
 (k=some (racingTax a) ∨ k=some (breedingTax a)) ∧
 (∀ v, k=some v → racingTax a≤v ∧ breedingTax a≤v) := by simp [amountHorse,h]; omega
def horseTax (a : Horse) : Except String HorseResult :=
 if !a.classificationVerified || a.history.registeredMaleDifferentMares>a.differentMaresForRacing ||
    (a.broodmare && a.differentMaresForRacing>0) ||
    (a.history.ageJanuary=0 && !foal a.history && !a.history.petExempt) then
   .error "Confirm breed, age, registration, all qualifying activity and competing classifications."
 else .ok (amountHorse a)
def raceDay (year : Nat) (closed : List Date) :=
 (Returns.following ⟨year,2,15⟩ closed).map (fun d => Secured.Moment.mk d 1020)
def monthNumber (d : Date) := d.year*12 + d.month
def latePct (due stop : Secured.Moment) :=
 if stop.value < due.value then 0 else 6+(monthNumber stop.day - monthNumber due.day)
theorem late_same_month (d t : Secured.Moment) (h : d.value≤t.value)
 (same : monthNumber d.day=monthNumber t.day) : latePct d t=6 := by simp [latePct,Nat.not_lt.mpr h,same]
def reportPct (late fraudulent : Bool) : Option Nat :=
 if late && fraudulent then none else some (if late then 10 else if fraudulent then 25 else 0)
def annual : Article "CA:5722" :=
  ⟨onFacts horseTax⟩
def horseDue : Article "CA:5761" :=
  ⟨onFacts (fun q : Nat × History =>
    let (year,h) := q
    (domicile h,LevyAuthority.attach year))⟩
def unpaid : Article "CA:5762" :=
  ⟨onFacts (fun q : Nat × List Date =>
    let (year,closed) := q
    raceDay year closed)⟩
def penalties : Article "CA:5763" :=
  ⟨onFacts (fun q : Nat × Secured.Moment × Secured.Moment =>
    let (taxDollars,due,paid) := q
    taxDollars*latePct due paid)⟩
def immediate : Article "CA:5764" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (jeopardized,assessed) := q
    if jeopardized then some assessed else none)⟩
def audit : Article "CA:5765" :=
  ⟨onFacts (fun boardRequires469 : Bool => (true,boardRequires469))⟩
def period : Article "CA:5766" :=
  ⟨onFacts (fun q : Date × Date =>
    let (due,assessment) := q
    due.stamp ≤ assessment.stamp && assessment.stamp ≤ (months due 60).stamp)⟩
def filingPenalty : Article "CA:5767" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (late,fraudulent,taxDollars,lateCents) := q
    (reportPct late fraudulent).map (fun r => taxDollars*r+lateCents))⟩
def businessBooks : Article "CA:5768" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (requested,caPrincipal,agreed) := q
    requested && (caPrincipal || agreed))⟩
def forms : Article "CA:5781" :=
  ⟨CivicProperty.institution "Board makes necessary reasonable rules and prepares forms."⟩
def timelyReport : Article "CA:5782" :=
  ⟨onFacts (fun q : Secured.Moment × Secured.Moment =>
    let (deadline,filed) := q
    decide (filed.value≤deadline.value))⟩
def transferTax : Article "CA:5783" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (otherCounty,amountDueOther) := q
    if otherCounty then some (amountDueOther,true) else none)⟩
def horseShares : Article "CA:5790" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (withCity,tax,interest,penalty) := q
    schools withCity (tax+interest+penalty))⟩
def idle (age : Nat) (arabian : Bool) : Horse :=
 ⟨⟨true,age,arabian,false,false,false,0,true,false,some (.here "county"),.outOfState⟩,
   true,0,[],false,0,false,false,false,0⟩
def competing (age : Nat) (raced : Bool) : Horse :=
 let a := idle age false
 {a with history:={a.history with enteredLastYear:=raced,registeredMaleDifferentMares:=3},
         differentMaresForRacing:=3,priorStudFeesCents:=[250000,500000],
         grossPriorRacingCents:=if raced then 10100000 else 0}
example :
    let h := idle 13 false
    let mare := {h with broodmare:=true,history:={h.history with registeredMareBredToRegisteredMale:=true}}
    (amountHorse mare).taxDollars=some 12 ∧
    (amountHorse {mare with history:={mare.history with enteredLastYear:=true}}).taxDollars=some 40 := by decide +kernel
end TaxLaw.SpecialAssets
