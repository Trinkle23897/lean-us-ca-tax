import TaxLaw.StateRatesAndTables

namespace TaxLaw.IncomeDeductionsLaw
open Lean Investment CodeConstructionLaw
open TaxCode.Individual (Filing)

structure InvestmentFacts where
  person : Subject
  ledger : Investment.Ledger
  recognizedAmountsAndAllocationsVerified : Bool
  deriving Repr, ToJson, FromJson

def activeInvestment (x : InvestmentFacts) :=
  x.recognizedAmountsAndAllocationsVerified && x.person != .other && !exempt x.person

def thresholdFor (f : Filing) := TaxCode.Individual.A.niitThreshold f

def taxOnInvestment (x : InvestmentFacts) : EstimateLine :=
  let authority := x.recognizedAmountsAndAllocationsVerified && x.person != .other
  [clause authority (exempt x.person) (.signedDollars (Investment.due x.person (net x.ledger)))] ++
    missingEstimate (!x.recognizedAmountsAndAllocationsVerified) "Reconcile recognition, losses, deductions and pass-through allocations."

theorem same_investment_charge (x : InvestmentFacts) (n : Int) :
    ((taxOnInvestment x).map judge).head? = some (.enacted (.signedDollars n)) ↔
      activeInvestment x ∧ Imposition.investmentTax ⟨x.person,x.ledger⟩ = n := by
  simp [taxOnInvestment,activeInvestment,judge,clause,Imposition.investmentTax]
  grind

def investmentFiler : Subject → Option (Filing × Int × Nat × Nat)
  | .filer f a e d => some (f,a,e,d)
  | _ => none

def incomeAndThreshold (x : InvestmentFacts) : List EstimateLine :=
  let filer := investmentFiler x.person
  let (f,agi,exclusion,disallowed) := filer.getD (.single,0,0,0)
  let individual := activeInvestment x && filer.isSome
  let fiduciary := activeInvestment x && !filer.isSome
  let (estateIncome,distributed) := match x.person with
    | .estate a d | .trust a d _ => (a,d)
    | _ => (0,0)
  let nii := net x.ledger
  let gross := adjusted agi exclusion disallowed
  let limit := thresholdFor f
  let other := f == .mfj || f == .qss
  let amount := base x.person nii
  [taxOnInvestment x,
   baseLine individual amount ++ [clause individual False (.fractionalDollars (38*amount) 1000)],
   baseLine individual nii,
   baseLine individual (gross-limit).toNat,
   signedLine individual gross,
   signedLine individual limit,
   baseLine fiduciary amount ++ [clause fiduciary False (.fractionalDollars (38*amount) 1000)],
   baseLine fiduciary (nii-distributed),
   baseLine fiduciary (estateIncome-15650).toNat,
   signedLine fiduciary estateIncome,
   baseLine fiduciary 15650,
   signedLine individual limit,
   baseLine (individual && other) 250000,
   baseLine (individual && f == .mfs) 125000,
   baseLine (individual && !other && f != .mfs) 200000]

def source1411 : Item → Option Investment.Source
  | .business _ s | .receipt _ _ s | .disposition _ s => some s
  | _ => none
def class1411 : Item → Nat
  | .receipt .. => 18
  | .business .. => 19
  | .disposition .. | .activeInterest .. => 20
  | .distribution .. => 29

def classAmount (q : Investment.Ledger) (idx : Nat) :=
  ((q.entries.filter (fun e => class1411 e.item == idx)).map Investment.income).sum
def passThroughAmount (l : Investment.Ledger) (loss : Bool) :=
  (l.entries.map fun e => match e.item with
    | .activeInterest gain _ => if loss == decide (gain < 0) then Investment.income e else 0
    | _ => 0).sum

theorem each_receipt_once (xs : List Entry) (deductions : Nat) :
    let l := Investment.Ledger.mk xs deductions
    classAmount l 18 + classAmount l 19 + classAmount l 20 = (xs.map Investment.income).sum := by
  simp only [classAmount]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk item se =>
      cases item <;> simp [class1411] at * <;> try omega
      simpa [Investment.income,Investment.includible] using ih

def receipts8960 (x : InvestmentFacts) : List EstimateLine :=
  let ok := activeInvestment x
  let l := x.ledger
  let source := fun type : Investment.Source => ok && l.entries.any fun e => source1411 e.item == some type
  let trading := source .trading475
  let passive := source .passive469
  let sale := ok && l.entries.any (fun e => match e.item with | .activeInterest .. => true | _ => false)
  let filer := investmentFiler x.person
  let (_,agi,e,d) := filer.getD (.single,0,0,0)
  [taxLine ok "Classify recognized items after applying the relevant chapter 1 rules.",
   baseLine ok (net l),
   signedLine ok ((l.entries.map Investment.income).sum),
   signedLine ok (classAmount l 18),
   signedLine ok (classAmount l 19),
   signedLine ok (classAmount l 20),
   baseLine ok l.allowedAllocable,
   taxLine (trading || passive) "Trade or business within §1411(c)(2).",
   taxLine passive "Include the taxpayer's passive business items.",
   taxLine trading "Include trading in financial instruments or commodities.",
   taxLine (source .workingCapital) "Classify working capital outside the ordinary course of business.",
   taxLine sale "Apply the deemed asset-sale limit to the covered partnership or S corporation interest.",
   signedLine sale (passThroughAmount l false),
   signedLine sale (passThroughAmount l true),
   taxLine (ok && l.entries.any (fun p => class1411 p.item == 29)) "Exclude qualifying plan distributions from NII.",
   taxLine (ok && l.entries.any (·.taxed1401b)) "Exclude items taken into §1401(b) self-employment income.",
   signedLine (ok && filer.isSome) (adjusted agi e d),
   baseLine (ok && filer.isSome) e,
   baseLine (ok && filer.isSome) d,
   taxLine (exempt x.person) "The subject is exempt under subsection (e).",
   taxLine (x.person == .nonresidentAlien) "Nonresident alien without a contrary election.",
   taxLine (exempt x.person && x.person != .nonresidentAlien)
     "All unexpired interests of this trust are devoted to §170(c)(2)(B) purposes."]

def investmentPlan (x : InvestmentFacts) : Plan Effect :=
  ⟨"US:1411",incomeAndThreshold x ++ receipts8960 x⟩

def investmentYear : InvestmentFacts :=
  ⟨.filer .single 350000 12000 3000,
   ⟨[⟨.disposition 45000 .investment,false⟩,⟨.activeInterest 40000 11000,false⟩,
     ⟨.business 28000 .passive469,true⟩,⟨.receipt .interest 1500 .workingCapital,false⟩,
     ⟨.distribution .s408 20000,false⟩],2500⟩,true⟩
end TaxLaw.IncomeDeductionsLaw
