import TaxLaw.TransfersOfInventions
namespace TaxLaw.AssetCharacterLaw
open Lean
open Markets (Entry Four dual)
open California (Date)

/-- Isolated outright sale of a nondepreciable capital investment,
    a patent/invention/design/formula not separately a covered
    copyright or similar property. No §1239, §1249 or §1253 issue,
    installment, interest, other gain, AMT basis or wash sale. -/
structure Invention where
 heldFrom : Date
 transferred : Date
 createdOrReferenceBasis : Bool
 patentRights : Option Patent
 amountRealized : Nat
 cost : Nat
 unrelatedShortStockLoss : Nat
 wages : Nat
 supportedInvestmentAndResident : Bool
 deriving Repr,ToJson,FromJson

def value (p : Invention) := p.amountRealized-p.cost
def what (p : Invention) := work .newPatentDesignFormula p.createdOrReferenceBasis
def patentRule (p : Invention) :=
 match p.patentRights with | some q=>patent q | none=>some false
def scope (p : Invention) :=
 p.supportedInvestmentAndResident && p.heldFrom.valid && p.transferred.valid2025 &&
 (ISO.afterMonths p.heldFrom 12).valid && p.heldFrom.stamp < p.transferred.stamp &&
 p.amountRealized ≥ p.cost && p.wages≥60000 && p.wages+value p≤200000 &&
 p.patentRights.all (fun q => q.individual && !q.giftInheritanceOrDevise &&
     q.allRightsOrUndividedPiece && (!q.maker || p.createdOrReferenceBasis))

def put (p : Invention) (ordinaryTestCapital special : Bool) : Entry :=
 let g: Int := value p
 let l := -(p.unrelatedShortStockLoss:Int)
 if special || (ordinaryTestCapital && Markets.laterYear p.heldFrom p.transferred) then
    {capital:=⟨l,g⟩}
 else if ordinaryTestCapital then {capital:=⟨l+g,0⟩}
 else {ordinary:=g,capital:=⟨l,0⟩}

def entry (ca : Bool) (p : Invention) : Option Entry := do
 let c ← general ca (what p)
 let s ← patentRule p
 some (put p c s)
theorem different_work (ca : Bool) (p : Invention) :
 general ca (what p) = some (ca || !p.createdOrReferenceBasis) := by
 cases ca <;> cases h:p.createdOrReferenceBasis <;> simp [what,h] <;> decide +kernel
theorem rule_before_rate (ca : Bool) (p : Invention) (v : Entry) :
 entry ca p=some v ↔ ∃ b, patentRule p=some b ∧
  v=put p (ca || !p.createdOrReferenceBasis) b := by
 simp [entry,different_work,Option.bind_eq_some_iff];grind

def newLoss (p : Invention) (b : Bool) :=
 if b || !p.createdOrReferenceBasis then 0 else min (value p) (p.unrelatedShortStockLoss-3000)
def includible (e : Entry) := e.ordinary + e.capital.taxed .single
theorem offset_limit (p : Invention) (b : Bool) :
  includible (put p (!p.createdOrReferenceBasis) b) - includible (put p true b) =
     (newLoss p b:Int) := by
 cases b <;> cases h:p.createdOrReferenceBasis <;> cases g:Markets.laterYear p.heldFrom p.transferred <;>
   simp [newLoss,put,includible,Capital.Gains.taxed,Capital.lossLimit,h,g] <;> omega

def reader (p : Invention) : Personal.Input :=
 let b:=Markets.pay p.wages
 {b with base:={b.base with federalItemize:=some false,californiaItemize:=some false},
         prior2024?:=some ⟨2024,.single,true,true,true,none,none⟩}
def receipts (p : Invention) (u c : Entry) : Except String Personal.Output :=
 Markets.passive (reader p) (dual u c)
def ending (r : Personal.Output) := r.transition?.map History.Closing.to2026
def unused (e : Entry) := (-(e.capital.short+e.capital.long)-3000).toNat
theorem carry_for_each (p : Invention) (b : Bool) :
 unused (put p (!p.createdOrReferenceBasis) b) = unused (put p true b) + newLoss p b ∧
 unused (put p true b) = p.unrelatedShortStockLoss-value p-3000 := by
 cases b <;> cases h:p.createdOrReferenceBasis <;>cases g:Markets.laterYear p.heldFrom p.transferred <;>
   simp [newLoss,put,unused,h,g] <;> omega

def checkedIncome (p : Invention) (u c : Entry) (r : Personal.Output) :=
 r.federal.line.agi == (p.wages:Int)+includible u && r.california.worldAGI == (p.wages:Int)+includible c &&
   (ending r).any (fun y=>y.federal.short==(unused u:Int) && y.federal.long==0 && y.california==unused c)

structure Return where
 us : Entry
 ca : Entry
 owner : Personal.Output
 deriving Repr,ToJson

def invention (p : Invention) : Except String Return := do
 if !scope p then throw "Verify sole outright disposition, dates, eligibility, §1239, §1249, tax basis and stock loss"
 let some u := entry false p | throw "Review general or special federal treatment"
 let some c := entry true p | throw "Review general or special state treatment"
 let y ← receipts p u c
 if !checkedIncome p u c y then throw "Check netting and carryover in both schedules"
 return ⟨u,c,y⟩

def formula (created : Bool) : Invention :=
 ⟨⟨2023,6,12⟩,⟨2025,10,30⟩,created,none,70000,20000,18000,80000,true⟩
def grant (n : Nat) := {formula true with patentRights:=some (owns n),heldFrom:=⟨2025,4,8⟩}
def figures (x : Invention) := (invention x).toOption.map fun q=>
 let y:=q.owner
 (y.federal.line.agi,y.california.worldAGI,y.federal.line.netTax,y.california.netTax,
      (ending y).map (fun a=>(a.federal.short,a.california)))
end TaxLaw.AssetCharacterLaw
