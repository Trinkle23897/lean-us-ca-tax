import TaxLaw.EstateWorksheet
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

structure EstateDetail where
  mandatory706 : Bool
  unextendedCivilDue : Date
  first8971OutsideLimit? : Option Date
  atDeath : Worksheet
  alternate : Option Worksheet
  chosenAlternate : Bool
  valuationDays : List Date
  transferDSUE : Option Nat
  estateTaxCents : Nat
  generationTaxCents : Nat
  caDeathCents : Nat
  totalCents : Nat
  deriving DecidableEq, Repr, ToJson
def resolveEstate (x : EstateYear) : Except String EstateDetail := do
  let d := x.death
  let e := x.estateFiling
  let u := x.unified
  if !d.valid2025 || !x.domesticValuationsAndSchedulesConfirmed ||
     !e.actualEstateDue.valid || e.actualEstateDue.stamp < (dueEstate d).stamp ||
     !e.completeFiled.all (fun a => a.valid && a.stamp ≥ d.stamp) ||
     !x.items.all (fun t => t.held.valid d && t.earlierDisposition.all
                                        (fun s => s.valid && s.stamp ≥ d.stamp)) ||
     (x.items.map (·.key)).eraseDups.length != x.items.length ||
     (x.alternateElect && (x.alternate.isNone || e.completeFiled.isNone)) then
    throw "US citizen or domiciliary died in 2025. Confirm correct appraisal, ownership, exclusions, credits, §2035 paid tax, re-rated gift tax, due dates, no unmodelled elections, QDOT portability issues or duplicated interests."
  let gross := x.giftTaxIncludible2035+(x.items.map (fun t => includedValue t.held)).sum
  if !reasonable x.normal gross then throw "Review current deductions and each tax credit."
  let must := mandated ⟨true,gross,u.post1976TaxableNotInEstate,u.specificExemptionAfterSeptember8⟩
  let current := worksheet x gross x.normal
  let mut alternative := none
  if let some adj := x.alternate then
    let values := x.items.filterMap Appraised.correctedAlternate
    let total := x.giftTaxIncludible2035+values.sum
    if values.length != x.items.length || !reasonable adj total then
      throw "Alternate appraisal must cover each included interest, recomputed deductions and credits, removing lapse of time and duplicate deductions."
    alternative := some (worksheet x total adj)
  let chose := alternative.any (fun w =>
                   yes2032 x.alternateElect e.actualEstateDue e.completeFiled current.liability w.liability)
  let used := if chose then alternative.getD current else current
  let days := x.items.map (fun t => if chose then alternativeDay d t.earlierDisposition else d)
  let spouse := if transferCredit d must e then some (toSpouse u used.taxable) else none
  let due := if must then some (first8971 e.actualEstateDue (e.completeFiled.getD e.actualEstateDue)) else none
  let a := used.liability.creditedCh11Cents
  let b := used.liability.creditedCh13Cents
  let state := California.Fiduciary.estatePickup a a 0
  return ⟨must,dueEstate d,due,current,alternative,chose,days,spouse,a,b,state,a+b+state⟩

def married (amount : Nat) : SpouseTransfer := ⟨true,amount,true,false,none,.outright⟩
def noExtra : Allowances := ⟨⟨0,[],0,0,0⟩,[],[],[],0,[],[],0,none,0⟩
def ordinaryYear (gross := 16490000) : EstateYear :=
  ⟨⟨2025,2,5⟩,true,.ordinary,false,⟨0,0,0,0,0,0⟩,
   ⟨true,some ⟨2025,10,3⟩,⟨2025,11,5⟩,false,false⟩,
   [⟨1,.ownedOrDeemed gross,none,none⟩],0,noExtra,false,none⟩
def electionValues (toPartner : Bool) (gstFall := false) : EstateYear :=
  let x := ordinaryYear
  let m := if toPartner then [married 5000000] else []
  let v := {noExtra with survivor := m}
  {x with alternateElect := true, normal := {v with creditedGSTCents := if gstFall then 200000 else 0},
           alternate := some v,
           items := [⟨1,.ownedOrDeemed 13490000,none,some 12590000⟩,
             ⟨2,.ownedOrDeemed 3000000,some ⟨2025,3,1⟩,some 2900000⟩]}
def portabilityExample (bigger := false) (over := false) : EstateYear :=
  let x := ordinaryYear (13990000+(if bigger then 1 else 0))
  {x with normal := {noExtra with survivor := [married 5000000]},
           estateFiling := {x.estateFiling with completeFiled := some ⟨2030,2,if over then 6 else 5⟩, otherwiseEligibleForSimplifiedLateElection := true}}
def powerReturn (vote : Nat) (released := false) : EstateYear :=
  let x := ordinaryYear 12290000
  let p : Retention := ⟨⟨2018,1,1⟩,false,4000000,100000,true,false,true,vote,false,0,false,
       false,!released,released⟩
  let land : JointProperty := ⟨true,true,true,.contributions 1000000 0,1400000⟩
  let credit : PaidForeign := ⟨true,23000000,2500000,5000000⟩
  let costs : Expense := ⟨80000,[],1000000,0,20000⟩
  let b := {noExtra with expense := costs,foreign := [credit],foreignNetForUS := 2500000}
  {x with items := x.items++[⟨2,.retained p,none,none⟩,⟨3,.joint land,none,none⟩,
          ⟨4,.policy ⟨true,0,1100000,true,0,400000,false⟩,none,none⟩],normal := b}
end TaxLaw.Succession
