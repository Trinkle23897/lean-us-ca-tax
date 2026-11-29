import TaxLaw.FinanceVotes
namespace TaxLaw.Levy
open SourceReading Procedure Merchants Lean
inductive Item where
  | paintCan | otherSubstance | marker (flatOrAngled : Bool) (widthInchThousandths : Nat)
  | otherInstrument | outside
def maximumCents : Item → Nat
  | .paintCan | .otherSubstance => 10
  | .marker w n => if w && n ≥ 500 then 5 else 0
  | .otherInstrument => 5
  | .outside => 0
def retailMaterials : Article "CA:7287" :=
  ⟨direct (fun localRetailElectionItem : Poll × Item => superVote localRetailElectionItem.1)
    (fun x => maximumCents x.2)⟩
def lasts : Article "CA:7287.2" :=
  ⟨onFacts (fun signedEffectiveRepeal : Date × Date × Date =>
    let (s,t,r) := signedEffectiveRepeal
    civilDay s < civilDay t && civilDay r ≤ civilDay (months t 60))⟩
def namedItem : Item → Bool | .paintCan | .marker .. => true | _ => false
def collection : Article "CA:7287.4" :=
  ⟨direct (fun x : Item × Nat => namedItem x.1 && 0 < x.2 && x.2 ≤ maximumCents x.1)
    (fun x => (x.2,"Collect from consumer at sale and give receipt"))⟩
def budget : Article "CA:7287.6" :=
  ⟨onFacts (fun localReceiptsCostsYear : Nat × Nat × Nat =>
    let (revenue,cost,y) := localReceiptsCostsYear
    (revenue-cost,California.Date.mk (y+1) 3 15,"Only graffiti removal or prevention, including designated youth education"))⟩
def markingRules : Article "CA:7287.8" :=
  ⟨onFacts (fun _ : Unit => ("Board shall administer and enforce","Board may adopt and enforce rules"))⟩
def markingProcedure : Article "CA:7287.9" :=
  ⟨direct (fun practicableOverridden : Bool × Bool => practicableOverridden.1 && !practicableOverridden.2)
    (fun _ => [6451,6701,6901,7051])⟩
structure Period where
  year : Nat
  actuallyFiled : Option Date
  fraudOrIntent : Bool
  overpayment : Date
  coveredDeterminationFinal : Option Date
def dueMark (y : Nat) : Date := ⟨y+1,2,15⟩
def markingNotice (p : Period) : Option Date :=
  if p.fraudOrIntent then none else
  match p.actuallyFiled with
  | none => some (months (dueMark p.year) 96)
  | some d => some (months (laterDay d (dueMark p.year)) 36)
def markingRefund (p : Period) : Date :=
  laterDay (months (dueMark p.year) 36)
    (months (laterDay (p.coveredDeterminationFinal.getD p.overpayment) p.overpayment) 6)
def annualMark : Article "CA:7287.10" :=
  ⟨onFacts (fun p : Period => (dueMark p.year,markingNotice p,markingRefund p,
    "Subject to timely claims and §6488 waivers. Interest to each succeeding 15th."))⟩
theorem thin_marker (n : Nat) : maximumCents (.marker true n) = 5 ↔ n ≥ 500 := by
  unfold maximumCents; grind
end TaxLaw.Levy
