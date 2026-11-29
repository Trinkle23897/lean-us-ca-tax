import TaxLaw.StockLossAfterNOL
namespace TaxLaw.CarryLaw
open Lean
open Loss
deriving instance ToJson,FromJson for Choice
deriving instance ToJson,FromJson,Repr for Target
deriving instance ToJson for UseBack
-- Consecutive calendar years. The supplied due date must include
-- any extension, and be for the return for deadlineYear.
structure CarryElection where
 year : Nat
 category : Regime
 overall : Nat
 farmingOnly : Nat
 priorElection : Choice
 requested : Choice
 filed : California.Date
 returnForYear : Nat
 deadline : California.Date
 properManner : Bool
 includes965 : Bool
 deriving Repr,ToJson,FromJson
def canGoBack (x : CarryElection) :=
 x.overall>0 && (if covidWindow x.year then x.category !=.reit
  else x.category==.nonLife || x.farmingOnly>0)
def eligibleChoice (x : CarryElection) :=
 election x.priorElection x.requested x.year x.filed.stamp x.deadline.stamp x.properManner (canGoBack x) x.includes965
def definedChoice (x : CarryElection) :=
 x.year≥2018 && x.returnForYear==deadlineYear x.year && x.deadline.valid && x.filed.valid &&
 (x.priorElection==.retain || canGoBack x) &&
 (x.priorElection !=.skip965 || (covidWindow x.year && x.includes965))
def choose (x : CarryElection) := if definedChoice x then some (eligibleChoice x) else none
def MakesChoice (x : CarryElection) :=
 x.properManner ∧ canGoBack x ∧ x.filed.stamp≤x.deadline.stamp ∧
 (x.requested=.skip965 → 2018≤x.year ∧ x.year≤2020 ∧ x.includes965)
theorem waiver_dates (x : CarryElection) (c : Choice) :
 choose x=some c ↔ definedChoice x ∧
 (x.priorElection≠.retain → c=x.priorElection) ∧
 (x.priorElection=.retain → (MakesChoice x → c=x.requested) ∧ (¬MakesChoice x → c=.retain)) := by
 unfold choose eligibleChoice election MakesChoice covidWindow
 grind
structure Opening where
 back : Back
 lastForwardYear : Option Nat
 deriving DecidableEq,ToJson,Repr
def opening (x : CarryElection) : Option Opening := do
 let w ← choose x
 let b ← usBack x.year x.overall x.farmingOnly (x.category==.nonLife) (x.category==.reit) (w==.all)
 return ⟨b,oldLimit x.year (x.category==.nonLife)⟩
def BackBounds (x : CarryElection) (w : Choice) (p : Opening) :=
 let f:=min x.overall x.farmingOnly
 p.lastForwardYear=(if x.category=.nonLife then some (x.year+20) else none) ∧
 (if w=.all ∨ (x.year≤2020 ∧ x.category=.reit) then p.back=⟨0,0,0,x.overall⟩
  else if x.year≤2020 then p.back=⟨5,x.overall,0,0⟩
  else if x.category=.nonLife then p.back=⟨2,x.overall,0,0⟩
  else p.back=⟨if f=0 then 0 else 2,0,f,x.overall-f⟩)
theorem operating_window (x : CarryElection) (p : Opening) :
 opening x=some p ↔ ∃ w, choose x=some w ∧ BackBounds x w p := by
 cases p
 cases h:choose x with
 | none=>simp [opening,h]
 | some w=>
   have k:=((waiver_dates x w).mp h).1
   have start:¬ x.year<2018:=by simp [definedChoice] at k;omega
   simp [opening,h,usBack,oldLimit,start,BackBounds];grind

structure OldTarget where
 loss : CarryElection
 remaining : Nat
 target : Target
 deriving Repr,ToJson,FromJson
def intoYear (x : OldTarget) : Option UseBack := do
 let p ← opening x.loss
 let y:=x.loss.year
 let t:=x.target
 let avail:=min x.remaining (p.back.farm+p.back.regular)
 if t.receivingYear≥y || y>t.receivingYear+p.back.years || avail==0 then return ⟨0,false,false⟩
 if covidWindow y then cares y avail (x.loss.category==.reit) (x.loss.category==.life) (eligibleChoice x.loss) t
 else if t.recipientsLawVerified then some ⟨min avail t.modifiedTaxableCapacity,false,false⟩
 else none
def AllowedYear (x : OldTarget) (p : Opening) :=
 let t:=x.target
 let y:=x.loss.year
 t.receivingYear<y ∧ y≤t.receivingYear+p.back.years ∧ x.remaining>0 ∧ p.back.farm+p.back.regular>0 ∧
 (covidWindow y → y≤t.receivingYear+5 ∧ x.loss.category≠.reit ∧ ¬t.reitYear ∧
      eligibleChoice x.loss≠.all ∧ (eligibleChoice x.loss=.skip965 → ¬t.section965aAmount))
def AppliedBack (x : OldTarget) (p : Opening) (u : UseBack) :=
 let t:=x.target
 (¬AllowedYear x p ∧ u=⟨0,false,false⟩) ∨
 (AllowedYear x p ∧ t.recipientsLawVerified ∧
  u.amount=min x.remaining (min (p.back.farm+p.back.regular) t.modifiedTaxableCapacity) ∧
  (u.deemed965n ↔ covidWindow x.loss.year ∧ t.section965aAmount) ∧
  (u.oldOperationsLoss ↔ covidWindow x.loss.year ∧ x.loss.category=.life ∧
                           t.lifeInsuranceYear ∧ t.receivingYear<2018))
theorem receiving_year (x : OldTarget) (u : UseBack) :
 intoYear x=some u ↔ ∃ p, opening x.loss=some p ∧ AppliedBack x p u := by
 cases h:opening x.loss with
 | none=>simp [intoYear,h]
 | some p=>
   cases u
   simp [intoYear,h,cares,AppliedBack,AllowedYear, Nat.min_assoc]
   grind (splits := 17)
def farmer : CarryElection :=
 ⟨2025,.usual,70000,45000,.retain,.all,⟨2026,10,16⟩,2025,⟨2026,10,15⟩,true,false⟩
def lifeBack : CarryElection :=
 ⟨2019,.life,55000,0,.retain,.skip965,⟨2021,4,15⟩,2020,⟨2021,4,15⟩,true,true⟩
def insurerYear (skip : Bool) : OldTarget :=
 ⟨{lifeBack with requested:=if skip then .skip965 else .retain},55000,⟨2017,true,false,true,true,27000⟩⟩
end TaxLaw.CarryLaw
