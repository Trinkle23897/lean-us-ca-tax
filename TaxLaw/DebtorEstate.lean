import TaxLaw.OpportunityReturn
namespace TaxLaw.Elections
open Lean SourceReading
open California (Date)
open TaxCode.Individual

structure Petition where
  chapter : Nat
  individual : Bool
  dismissed : Bool
  start : Date
  nonexemptAssets : Bool
  splitTimelyElected : Bool
  marriedSpouseTimelyElects : Bool
  firstPeriodJoint : Bool
  deriving Repr, ToJson, FromJson
def separateEstate (d : Petition) :=
  (d.chapter == 7 || d.chapter == 11) && d.individual && !d.dismissed
def firstShort (d : Petition) :=
  separateEstate d && d.nonexemptAssets && d.splitTimelyElected
def bothSplit (d : Petition) :=
  firstShort d && d.marriedSpouseTimelyElects && d.firstPeriodJoint
def nonsaleTransfer (q : Petition) (toEstateOrBackAtTermination saleExchange : Bool) :=
  separateEstate q && toEstateOrBackAtTermination && !saleExchange
def personalPetition : Article "US:1398" :=
  ⟨direct separateEstate (fun d => (Filing.mfs,firstShort d,bothSplit d))⟩
def noOtherEntity : Article "US:1399" :=
  ⟨direct (fun d => !separateEstate d) (fun _ => false)⟩
-- Corporate custodian operating the property/business files on
-- the corporation's behalf. Collection remains on the same basis.
inductive Custodian where
  | receiver | trusteeTitle11 | assignee | other
  deriving DecidableEq
def controlledReturns : Article "CA:18606" :=
  ⟨direct (fun t : Custodian × Bool => t.1 != .other && t.2) (fun t => (t.1,true,true))⟩

structure DebtorReceipts where
  acquiredBeforeCase : Nat
  subsequentlyEstateEntitled : Nat
  subsequentlyPersonal : Nat
  estateExpensesOnly : Nat
  deriving Repr, ToJson, FromJson
def receipts (r : DebtorReceipts) := r.acquiredBeforeCase+r.subsequentlyEstateEntitled+r.subsequentlyPersonal
def toEstate (q : Petition) (r : DebtorReceipts) :=
  if separateEstate q then r.subsequentlyEstateEntitled else 0
def toDebtor (q : Petition) (r : DebtorReceipts) := receipts r-toEstate q r
theorem only_one_owner (p : Petition) (r : DebtorReceipts) :
    toDebtor p r+toEstate p r = receipts r ∧
    (p.dismissed → toDebtor p r = receipts r ∧ firstShort p = false) := by
  simp only [firstShort,toDebtor,toEstate,receipts,separateEstate]; grind

structure Proceedings where
  petition : Petition
  income : DebtorReceipts
  ordinaryStandardDeductionOnlyNoSeparateTaxes : Bool
  deriving Repr, ToJson, FromJson
structure EstateAssessment where
  separate : Bool
  debtorSecondStarts : Option Date
  spouseFollows : Bool
  debtorGross : Nat
  estateGross : Nat
  requires1041 : Bool
  requires541 : Bool
  estateUSTaxable : Nat
  estateCATaxable : Nat
  federalEstateRegular : Int
  stateEstateRegular : Int
  combinedEstateRegular : Int
  deriving Repr, ToJson, DecidableEq
def return541 (gross net : Nat) (amt : Bool) := gross > 10000 || net > 1000 || amt
def assessEstate (x : Proceedings) : Except String EstateAssessment := do
  let p := x.petition
  if !p.individual || !p.start.valid2025 || ![7,11,13].contains p.chapter ||
      (firstShort p && p.start.stamp == 20250101) ||
      !x.ordinaryStandardDeductionOnlyNoSeparateTaxes then
    throw "Federal entity rule differs from California chapter 12 filing language. Limit to individual chapters 7, 11, 13. Establish title, dates, no amended periods or additional taxes, only ordinary income and allowed administrative expenses."
  let g := toEstate p x.income
  let ca := g-x.income.estateExpensesOnly
  if ca > 1000000 then throw "Review other taxes and high-income reductions."
  let us := ca-15750
  let a := if us == 0 then 0 else C.line16Tax .mfs us
  let b := max 0 (California.schedule (California.bands .mfs) ca-10)
  return ⟨separateEstate p,if firstShort p then some p.start else none,bothSplit p,
    toDebtor p x.income,g,g ≥ 15750,return541 g ca false,us,ca,a,b,a+b⟩
def trustCase (assets dismissed : Bool) (gross := 15750) : Proceedings :=
  ⟨⟨7,true,dismissed,⟨2025,4,16⟩,assets,true,true,true⟩,⟨32000,gross,55000,3000⟩,true⟩
theorem no_assets (p : Petition) (h : p.nonexemptAssets = false) :
    firstShort p = false ∧ bothSplit p = false := by simp [firstShort,bothSplit,h]
end TaxLaw.Elections
