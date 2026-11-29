import TaxLaw.DeferredSaleByRelative
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (Tracking Form)
deriving instance Repr,FromJson,ToJson for Tracking
/-- RTC §§18032 and 24953. One real property exchange after
    application of §1031. A final FTB 3840 under the instructions
    is separate from the required pre-recognition annual returns. -/
def withinPeriod (p : Tracking) :=
 p.initialFromCAtoOutsideWithDeferredUnder1031 ∧
   20140101≤p.exchangeTaxableYearStart ∧ p.exchangeTaxableYearStart/10000 ≤ p.year
def coherent (x : Tracking) :=
 (readDate x.exchangeTaxableYearStart).valid && x.year>0 &&
 x.completelyRecognizedYear.all (x.exchangeTaxableYearStart/10000≤·)
def report (p : Tracking) :=
 if coherent p then some (Disposition.filing p,Disposition.mayEstimate p) else none
def ReportResult (p : Tracking) (v : Form × Bool) :=
 let first:=p.exchangeTaxableYearStart/10000
 coherent p ∧
 (v.1=.exchange ↔ withinPeriod p ∧ p.year=first) ∧
 (v.1=.annual ↔ withinPeriod p ∧ p.year>first ∧ ∀ y,p.completelyRecognizedYear=some y → p.year<y) ∧
 (v.1=.finalStatement ↔ withinPeriod p ∧ first<p.year ∧ p.completelyRecognizedYear=some p.year) ∧
 (v.2=true ↔ (v.1=.annual ∨ v.1=.exchange) ∧ p.failedInformationFiling ∧ p.failedAlsoRequiredReturn)
theorem until_recognition (p : Tracking) (v : Form × Bool) :
 report p=some v ↔ ReportResult p v := by
 have ft:coherent p → (p.exchangeTaxableYearStart/10000≥2014 ↔ 20140101≤p.exchangeTaxableYearStart):=by
   intro h
   have t := ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)
   unfold California.Date.valid readDate at t
   simp only [Bool.and_eq_true,decide_eq_true_eq] at t;omega
 have q:=Disposition.two_failures p
 rcases v with ⟨f,b⟩
 cases h:coherent p
 · simp [ReportResult,report,h]
 have z:=ft h
 simp only [Disposition.reportRequired,Bool.or_eq_true,beq_iff_eq] at q
 simp only [report,h,ite_true,Option.some.injEq, Prod.mk.injEq,ReportResult, true_and]
 cases t:p.completelyRecognizedYear <;>cases f <;>
  simp [Disposition.filing,withinPeriod,t] at * <;>grind

/-- Only the exemption from the chapter starting at Government
    Code §11340. No waiver under unrelated legal authority. -/
def stateProcess (x : Bool × Bool) := x.1 && x.2
theorem standards_exempt (x : Bool × Bool) (b : Bool) :
 some (stateProcess x)=some b ↔ (b=true ↔ x.1 ∧ x.2) := by
 cases b <;>simp [stateProcess]

def stillOwn : Tracking:=⟨20240101,true,2025,none,true,false⟩
theorem yearly_3840 :
 report stillOwn=some (.annual,false) ∧
 report {stillOwn with failedAlsoRequiredReturn:=true}=some (.annual,true) ∧
 report {stillOwn with completelyRecognizedYear:=some 2025}=some (.finalStatement,false) ∧
 report {stillOwn with completelyRecognizedYear:=some 2024}=some (.none,false) := by decide +kernel
end TaxLaw.ExchangeGainLaw
