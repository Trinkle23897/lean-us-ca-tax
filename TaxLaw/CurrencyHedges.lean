import TaxLaw.OptionsAndDelivery
import TaxLaw.CurrencySources
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
open ReceiptsLaw (ExchangeItem WhereFX Located)
structure SwapSet where
 yearBegins : Date
 businessAvoidingFXRiskOnProperty : Bool
 orOnBorrowingOrObligation : Bool
 identifiedBySecretaryOrTaxpayer : Bool
 allowedUnderRegulations : Bool
 -- Each entry is (covered §988 ignoring §§475/1256, §988(a)(1)(B) election).
 transactions : List (Bool × Bool)
 deriving Repr,ToJson,FromJson
def groupRisk (h : SwapSet) :=
 (h.businessAvoidingFXRiskOnProperty || h.orOnBorrowingOrObligation) &&
  h.identifiedBySecretaryOrTaxpayer && h.allowedUnderRegulations && h.transactions.any (fun x=>x.1 && !x.2)
def useTogether (q : SwapSet) : Option (Option (List Nat)) :=
 if q.yearBegins.valid && 19970101≤q.yearBegins.stamp then
    some (if groupRisk q then some [475,1092,1256] else none)
 else none
def Year988 (q : SwapSet) :=
 (q.businessAvoidingFXRiskOnProperty ∨ q.orOnBorrowingOrObligation) ∧ q.identifiedBySecretaryOrTaxpayer ∧
 q.allowedUnderRegulations ∧ (true,false)∈q.transactions
theorem one_business_hedge (q : SwapSet) (v : Option (List Nat)) :
 useTogether q=some v ↔ q.yearBegins.valid ∧ 19970101≤q.yearBegins.stamp ∧
 (v.isSome ↔ Year988 q) ∧ (v.isSome → v=some [475,1092,1256]) := by
 have a:groupRisk q ↔ Year988 q:=by
   simp [groupRisk,Year988,and_assoc]
 cases v <;>simp [useTogether,←a] <;>grind
def domestic (q : WhereFX) :=
 if q.item.individual then none else some (ReceiptsLaw.measureFX q.item,ReceiptsLaw.source988 true q)
theorem no_place_rule (q : WhereFX) (v : Overseas.FX × Located) :
 domestic q=some v ↔ ¬q.item.individual ∧ ReceiptsLaw.Character988 q.item v.1 ∧ v.2=.outsideParagraph := by
 have h:=ReceiptsLaw.every_cent q.item v.1
 rcases v with ⟨a,b⟩;simp [domestic,ReceiptsLaw.source988] at *;grind
def effectiveDealer (q : Date) :=
 if q.valid then some (decide (19970101≤q.stamp)) else none
theorem effective_mark (q : Date) (v : Bool) :
 effectiveDealer q=some v ↔ q.valid ∧ (v=true ↔ q.stamp≥19970101) := by
 simp [effectiveDealer];grind
def groups : SwapSet:=⟨⟨2025,1,1⟩,false,true,true,true,[(false,false),(true,false)]⟩
def exporter : WhereFX:={ReceiptsLaw.abroad with
 item:={ReceiptsLaw.abroad.item with individual:=false},residence:=.booksUnit false}
def evaluateHedge (q : SwapSet × Disposition.Straddle) :=
 (useTogether q.1).bind (fun r=>if r.isSome then some none else lossAllowed q.2)
theorem integrated_first (q : SwapSet × Disposition.Straddle) (v : Option Disposition.LossTerms) :
 evaluateHedge q=some v ↔
 (useTogether q.1=some (some [475,1092,1256]) ∧ v=none) ∨
 (useTogether q.1=some none ∧ lossAllowed q.2=some v) := by
 cases h:useTogether q.1
 · simp [evaluateHedge,h]
 · rename_i x
   have g:=(one_business_hedge ..).mp h
   cases x <;>simp [evaluateHedge,h] <;>grind
end TaxLaw.ReplacementLaw
