import TaxLaw.SpecialRates
namespace TaxLaw.LevyAuthority
open SourceReading Procedure Merchants Lean
def elected (yes voting : Nat) := yes≤voting && 2*yes>voting
theorem tied_denied (yes : Nat) : elected yes (2*yes)=false := by simp [elected]
def functional (duties revenues organization : Bool) := duties && revenues && !organization
theorem reorganization_preempts (s t : Bool) : functional s t true=false := by simp [functional]
def agencyYears (transferred assessed expenses nonTransfer : Nat) (oldRate : Nat) : Option (Nat × Nat × Nat) :=
 let part := 1000000*expenses - min (1000000*nonTransfer) (100000*expenses)
 let value := oldRate*assessed
 if assessed=0 || nonTransfer>expenses || part>value then none else some (transferred+1,value-part,assessed)
theorem sender_decreases (a b c d r yr n total : Nat)
 (h : agencyYears a b c d r=some (yr,n,total)) : n≤r*total ∧ yr=a+1 := by
 unfold agencyYears at h
 grind
example : agencyYears 1976 100000 201 60 2500 = some (1977,69100000,100000) := by decide
def elector : Article "CA:2285" :=
  ⟨onFacts (fun q : Option Bool × Bool × Bool × Bool × Bool =>
    let (specific,registeredAnywhere,residentVoter,authorizedLandowner,castOnce) := q
    specific.getD (if registeredAnywhere then residentVoter else authorizedLandowner && castOnce))⟩
def localBallot : Article "CA:2286" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (addedOnly,improvementWithinCap,bondVoted,yes,total) := q
    (addedOnly || improvementWithinCap || bondVoted, elected yes total))⟩
def unanimous : Article "CA:2287.5" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Date =>
    let (noVote,completeForms,formed,delivered) := q
    noVote && completeForms && DefaultSale.noticeWindow 0 30 formed delivered)⟩
def countyElection : Article "CA:2288" :=
  ⟨onFacts (fun q : Date × Date × Date =>
    let (callDate,compiled,election) := q
    DefaultSale.noticeWindow 74 120 callDate election && DefaultSale.noticeWindow 15 30 compiled election)⟩
def combineVote : Article "CA:2289" :=
  ⟨onFacts (fun practicable : Bool => if practicable then "combine elections" else "give reasons in resolution")⟩
def organization : Article "CA:2295" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (formedOrDissolved,territorialAdjustment) := q
    formedOrDissolved || territorialAdjustment)⟩
def boundary : Article "CA:2296" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (adjusted,exception2263) := q
    adjusted && !exception2263)⟩
def carryOver : Article "CA:2297" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (boundaryChanged,newService,existing) := q
    if boundaryChanged || newService then some existing else none)⟩
def exceed : Article "CA:2298" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (prior,wanted) := q
    decide (wanted>prior))⟩
def impartial : Article "CA:2299" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (electionRequired,maximum) := q
    if electionRequired then some maximum else none)⟩
def functionalTest : Article "CA:2305" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (tasks,levying,reorganization) := q
    functional tasks levying reorganization)⟩
def articleEight : Article "CA:2306" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (affected,transferredService,transferredLevy,reorganization) := q
    affected && functional transferredService transferredLevy reorganization)⟩
def transferrer : Article "CA:2307" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Nat =>
    let (year,lastFullAssessed,actual,capitalOrAdminStays,prior) := q
    agencyYears year lastFullAssessed actual capitalOrAdminStays prior)⟩
def receiver : Article "CA:2308" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (priorPpm,value,actual,levyPpm) := q
    (ratio (priorPpm*value+actual*1000000) value,decide ((levyPpm-priorPpm)*value>1000000*actual)))⟩
def singleReset : Article "CA:2309" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (firstFull,requestedYear) := q
    firstFull == requestedYear)⟩
def localReport : Article "CA:2325" :=
  ⟨onFacts (fun fixed : Date => California.Statute.plusDays 15 fixed)⟩
def rateError : Article "CA:2325.1" :=
  ⟨onFacts (fun q : Bool × Nat × Bool =>
    let (found,year,refusal) := q
    (found,if found then some (year+1) else none,found && refusal))⟩
def missedFiling : Article "CA:2326" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (failedByOct15,required) := q
    reportCut10 failedByOct15 required)⟩
def smallRoll (n : Nat) (e : Event) (power : Bool) (y minute : Nat) : Lien :=
 ⟨2025,true,100*n,10000,false,20000,⟨⟨y,1,1⟩,minute⟩,e,power⟩
def registered (knows timely : Bool) : Certificate :=
 ⟨.unsecured true true false,0,27000,3200,⟨⟨2015,7,30⟩,600⟩,
   if timely then [⟨⟨2025,7,29⟩,1000⟩] else [],⟨⟨2025,7,30⟩,600⟩,
   true,true,true,false,knows,false,true⟩
def splitShares (fee : Bool) (day : Nat) : Project :=
 ⟨fee,⟨2024,11,day⟩,true,true,none,2025,[10000000,6500000,3500000]⟩
def noApproval (votes : Nat) (independent : Bool) : Emergency :=
 ⟨2025,true,votes,6,true,90000000,true,true,true,independent,true,240000,none⟩
end TaxLaw.LevyAuthority
