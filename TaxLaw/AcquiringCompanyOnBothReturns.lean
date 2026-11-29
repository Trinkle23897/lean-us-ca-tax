import TaxLaw.TwoValuesOfOneHome
namespace TaxLaw.ReplacementLaw
open Lean
open Rebuilding (fileLand Land LandTax payment)
def verifyLand (s : Land) (v : LandTax) :=
 decide (proceeds false (payment false s)=some v.federalConversion ∧
    proceeds true (payment true s)=some v.californiaConversion)
def tender (s : Land) : Except String LandTax := do
 let z ← fileLand s
 if !verifyLand s z then throw "Compare both conversion periods, purchased portion and stock ownership."
 return z
def SeparateElections (s : Land) (v : LandTax) :=
 let z:=v.corporation
 fileLand s=.ok v ∧
 Postponed false (payment false s) v.federalConversion ∧
 Postponed true (payment true s) v.californiaConversion ∧
 v.federalConversion.recognized+v.federalConversion.deferred=s.gross-s.oldAdjustedBasis ∧
 v.californiaConversion.recognized+v.californiaConversion.deferred=s.gross-s.oldAdjustedBasis ∧
 (v.californiaConversion.deferred>0 → v.californiaBasis=none ∧ v.review24947BeforeUsingCABasis) ∧
 z.combined=z.us.netTax+z.ca.tax
theorem converted_company (s : Land) (v : LandTax) :
 tender s=.ok v ↔ SeparateElections s v := by
 have common:tender s=.ok v ↔ fileLand s=.ok v ∧ verifyLand s v:=by
   cases q:fileLand s <;>simp only [tender,q,Bind.bind,Except.bind]
   · simp
   · split <;> simp_all [pure,Except.pure] <;> grind
 rw [common]
 simp only [verifyLand,decide_eq_true_eq,all_gain_years]
 constructor
 · rintro ⟨o,a,b⟩
   obtain ⟨_,_,_,k,t⟩:=Rebuilding.corporate_tax s v o
   exact ⟨o,a,b,a.2.2.2.1,b.2.2.2.1,fun h=>⟨(t h).1,(t h).2.1⟩,k.trans (Int.add_comm ..)⟩
 · intro m; exact ⟨m.1,m.2.1,m.2.2.1⟩
def assessments (votes : Nat) (late : Bool) : Land :=
 let l:=Rebuilding.ranch true late
 let c:=l.firmExcludingEvent.company
 {l with
    firmExcludingEvent:=CorpContact.ordinaryFiling {c with operatingProfit:=750000,stateDeduction:=.currentLiabilityDeductible},
    stock:=some {Rebuilding.controlled with votes},latestApprovedFTB:=some ⟨2028,3,1⟩}
def dueOnLand (q : Land) := (tender q).toOption.map fun v=>
 (v.federalConversion.recognized,v.californiaConversion.recognized,v.federalBasis,
    v.federalTargetReductions.map (·.total),v.corporation.us.netTax,v.corporation.ca.tax)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 26000 in
set_option synthInstance.maxSize 10000 in
theorem votes_and_authorization :
 dueOnLand (assessments 800 false)=some (20000,20000,200000,some 55001,147406,68068) ∧
 dueOnLand (assessments 799 false)=some (100000,100000,280000,some 0,162721,75140) ∧
 dueOnLand (assessments 800 true)=some (100000,20000,280000,some 0,164206,68068) := by decide +kernel
end TaxLaw.ReplacementLaw
