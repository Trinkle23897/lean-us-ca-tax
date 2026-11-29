import TaxLaw.MatchingShares
namespace TaxLaw.ReplacementLaw
open Lean
open Trade (Purchase)
open California (Date)
structure Sequence where
 reviewedFrom : Date
 reviewedThrough : Date
 oneUniformSecurityNoDealerStraddleOptionsOrOtherTransactions : Bool
 sameDaySalesOrderKnown : Bool
 purchasesInTrueAcquisitionOrderAndRetained : Bool
 californiaIraTreatmentConfirmed : Bool
 dispositions : List SaleLeg
 replacements : List Purchase
 deriving Repr,ToJson,FromJson
def saleOrder (established : Bool) (a b : SaleLeg) :=
 a.sold.stamp<b.sold.stamp || (a.sold.stamp==b.sold.stamp && (established || a.acquired.stamp≤b.acquired.stamp))
def clearBlock (s : Sequence) (a : SaleLeg) :=
 a.acquired.stamp<s.reviewedFrom.stamp && a.shares>0 && a.sold.valid2025 &&
 Markets.possible a.acquired a.sold &&
 Trade.validHistory {shareLot a [] with reviewedFrom:=s.reviewedFrom,reviewedThrough:=s.reviewedThrough}
def surveyed (corporate : Bool) (s : Sequence) :=
 s.oneUniformSecurityNoDealerStraddleOptionsOrOtherTransactions && s.purchasesInTrueAcquisitionOrderAndRetained &&
 !s.dispositions.isEmpty && s.dispositions.all (clearBlock s) &&
 s.dispositions.Pairwise (fun a b=>saleOrder s.sameDaySalesOrderKnown a b=true) &&
 Trade.ordered s.replacements && s.replacements.all (fun p=>
 p.onDate.valid && s.reviewedFrom.stamp≤p.onDate.stamp && p.onDate.stamp≤s.reviewedThrough.stamp &&
 p.shares>0 && (!p.inOwnIra || (!corporate && s.californiaIraTreatmentConfirmed)))
def fourLedgers (q : Sequence) : Markets.Four Tape :=
 let run:=(fun b=>trades b q.dispositions q.replacements)
 ⟨run (·.federal),run (·.form6251),run (·.california),run (·.scheduleP)⟩
def pairedLedgers (corp : Bool) (q : Sequence) :=
 if surveyed corp q then some (fourLedgers q) else none
def Reconciles (q : Sequence) (a : Tape) :=
 ∀ i, unpaired a i+sumUsed a i=units q.replacements i
def SoundBooks (corp : Bool) (q : Sequence) (r : Markets.Four Tape) :=
 surveyed corp q ∧ r=fourLedgers q ∧
 Reconciles q r.federal ∧ Reconciles q r.california ∧ Reconciles q r.form6251 ∧ Reconciles q r.scheduleP
theorem no_share_consumed_twice (corp : Bool) (q : Sequence) (v : Markets.Four Tape) :
 pairedLedgers corp q=some v ↔ SoundBooks corp q v := by
 simp only [pairedLedgers,SoundBooks]
 split
 · rename_i yes
   constructor
   · intro h
     cases Option.some.inj h
     exact ⟨yes,rfl,never_twice (·.federal) q.dispositions q.replacements,
       never_twice (·.california) q.dispositions q.replacements,
       never_twice (·.form6251) q.dispositions q.replacements,
       never_twice (·.scheduleP) q.dispositions q.replacements⟩
   · intro h;rw [h.2.1]
 · rename_i no
   simp [no]
def dollarAmount (t : Tape) (long : Bool) :=
 ((t.row.filter (fun r=>r.2.1==long)).map (fun z=>z.2.2.reportedCents)).sum
def exactTotals (x : Tape) :=
 dollarAmount x false%100==0 && dollarAmount x true%100==0
def gains (s : Tape) : Markets.Entry :=
 { capital:=⟨dollarAmount s false/100,dollarAmount s true/100⟩ }
theorem reconciled_total (x : Tape) (v : exactTotals x) :
 (gains x).capital.short*100=dollarAmount x false ∧ (gains x).capital.long*100=dollarAmount x true := by
 simp [exactTotals,gains] at *;omega
def stocks (day : Nat) (ira : Bool := false) : Sequence :=
 ⟨⟨2025,11,1⟩,⟨2026,1,20⟩,true,true,true,ira,
   [⟨⟨2025,5,1⟩,⟨2025,12,9⟩,200,10000,Markets.dual 16000 9000⟩,
    ⟨⟨2023,9,1⟩,⟨2025,12,16⟩,300,10000,Markets.dual 12000 12500⟩],
   [⟨⟨2026,1,day⟩,250,9500,true,ira⟩]⟩
end TaxLaw.ReplacementLaw
