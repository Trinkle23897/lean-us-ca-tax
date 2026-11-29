import TaxLaw.StateBequests
namespace TaxLaw.Legacy
open Lean SourceReading Succession
open California (Date)

structure HistoricalGST where
  event : Date
  taxableChapter13 : Bool
  originalCAResident : Bool
  includesCAProperty : Bool
  federalCreditCents : Nat
  elsewhereChargedAndCredited : Nat
  total : Nat
  deriving Repr, ToJson, FromJson
def connectedGST (g : HistoricalGST) :=
  g.taxableChapter13 && (g.originalCAResident || g.includesCAProperty)
def gstCents (v : HistoricalGST) : Option Nat :=
  if !v.event.valid || v.event.stamp < 19870925 then none
  else if v.event.year ≥ 2005 || !connectedGST v then some 0
  else California.Fiduciary.gstPickup v.federalCreditCents v.elsewhereChargedAndCredited v.total
def titleLaw : Article "CA:16700" :=
  ⟨direct (fun inThisPart : Bool => inThisPart) (fun _ => "Generation Skipping Transfer Tax Law")⟩
def transferBound : Article "CA:16702" := ⟨direct (fun _ => true) connectedGST⟩
def original : Article "CA:16703" :=
  ⟨direct (fun v : Bool × Option GST.Event => v.1) (fun a => a.2.isSome)⟩
def gstFederal : Article "CA:16704" := ⟨GST.amount.rule⟩
def generationPickup : Article "CA:16710" := ⟨direct (fun _ => true) gstCents⟩
theorem no_current_gst (v : HistoricalGST) (h : v.event.valid) (y : v.event.year ≥ 2005) :
    gstCents v = some 0 := by
  simp [gstCents,h,y,show ¬v.event.stamp < 19870925 by unfold Date.stamp; omega]

structure Return where
  triggered : Date
  caConnected : Bool
  requiredFederal : Bool
  unextended : Date
  actualExtension : Option Date
  resultingTaxCents : Nat
  deriving Repr, ToJson, FromJson
def returnDue (q : Return) := q.actualExtension.getD q.unextended
def oldEstate (d : Return) := d.caConnected && d.requiredFederal && regime d.triggered == .estateCredit
def oldGST (d : Return) :=
  d.caConnected && d.requiredFederal && 19870925 ≤ d.triggered.stamp && d.triggered.year < 2005
def initial (q : Return) := ("Controller",returnDue q,true) -- duplicate federal return
def dutyEstate : Article "CA:13501" := ⟨direct oldEstate initial⟩
def extension : Article "CA:13502" :=
  ⟨direct (fun q => oldEstate q && q.actualExtension.isSome) (fun q => (returnDue q,true))⟩
def dutyGST : Article "CA:16720" := ⟨direct oldGST initial⟩
def prescribed : Article "CA:16721" :=
  ⟨direct oldGST (fun a => (a.resultingTaxCents,true,true))⟩ -- prescribed form, perjury
def reviseGST : Article "CA:16722" :=
  ⟨direct (fun v : Bool × Nat × Nat => v.1 && v.2.2 != v.2.1)
      (fun (_,prior,changed) => ("Controller",true,(changed:Int)-prior))⟩

structure NewTax where
  day : Date
  originallyDue : Nat
  corrected : Nat
  additionalInterest : Nat
def onNotice (p : NewTax) :=
  if p.corrected > p.originallyDue then p.corrected-p.originallyDue+p.additionalInterest else 0
def immediateCopy : Article "CA:13503" :=
  ⟨direct (fun v : Bool × NewTax => v.1) (fun (_,t) => (t.day,true,onNotice t))⟩
def writtenNotice : Article "CA:13504" :=
  ⟨direct (fun v : Bool × NewTax => v.1) (fun (_,t) => (plusDays t.day 60,onNotice t))⟩
def delinquency (dueCents monthsOrParts : Nat) (reasonable federalWaiver : Bool) :=
  if reasonable || federalWaiver then 0 else DRD.ratio (5*min 5 monthsOrParts) 100 dueCents
def latePenalty : Article "CA:13510" :=
  ⟨direct (fun p : Return × Nat × Bool × Bool => oldEstate p.1)
    (fun (v,m,c,f) => delinquency v.resultingTaxCents m c f)⟩
theorem same_waiver (x m : Nat) (r : Bool) : delinquency x m r true = 0 := by simp [delinquency]
end TaxLaw.Legacy
