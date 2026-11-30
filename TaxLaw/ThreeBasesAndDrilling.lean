import TaxLaw.PreferenceAndSuspendedLoss
import TaxLaw.CorporateStatementsInThreeTests

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure BookComparison where
  began : Nat
  purpose : Alt.Basis
  ledger : Alt.StatementInput
  groupStatement : Bool := false
  consolidatedReturn : Bool := false
  debtFinanced514InUBTI : Nat := 0
  unrelated513 : Int := 0
  cost1620c : Nat := 0
  sharingDeductibleNow1606 : Nat := 0
  deriving Repr, ToJson, FromJson

def scopeOfBooks (q : BookComparison) :=
  let x := q.ledger
  (q.began==2025 || q.began==2026) && x.completeAllocationsElectionsAndAdjustments &&
    x.applicable != .absent && decide (x.fsLosses.map Corp.Loss.year).Nodup &&
    x.fsLosses.all (fun v => 2020≤v.year && v.year<q.began)

def lossAtOpen56A (q : BookComparison) :=
  ((q.ledger.fsLosses.filter (fun v => 2020≤v.year && v.year<q.began)).map Corp.Loss.remaining).sum

def financialBooks (q : BookComparison) : Alt.Books :=
  let x := q.ledger
  let moved := x.items.map (Alt.delta q.began q.purpose x.electFTC)
  let abroad := if q.purpose == .worldwide then (0,0)
                else Alt.cfc x.proRataCFCIncome x.priorNegativeCFC
  let net := x.net+moved.sum+abroad.1
  let liability := q.purpose == .liability
  let used := if liability then min (lossAtOpen56A q) (Corp.eighty net.toNat) else 0
  let remaining := if liability then lossAtOpen56A q - used + (-net).toNat else 0
  ⟨moved,abroad.1,abroad.2,net,used,net-used,remaining⟩

theorem ledger_conserves_book_losses (q : BookComparison) (h : q.purpose = .liability) :
    (financialBooks q).nextLoss + (financialBooks q).usedLoss =
      lossAtOpen56A q + (-(financialBooks q).beforeLoss).toNat := by
  simp only [financialBooks,h,beq_self_eq_true,ite_true]
  omega

/-- Only the ledger, not a component displayed on two statutory lines, is
    summed into the tax base. -/
def bookEntry56A (q : BookComparison) (item : Alt.Item) : List (Nat × Int) :=
  let v := Alt.delta q.began q.purpose q.ledger.electFTC item
  match item with
  | .periodAndGroup _ => [(2,v)]
  | .otherStock .. => [(5,v)]
  | .partnership _ share => [(6,v),(7,share)]
  | .foreign882 _ => [(12,v)]
  | .federalTax _ | .foreignIncomeTax .. => [(13,v)]
  | .disregarded _ => [(14,v)]
  | .patronage1382 _ => [(15,v)]
  | .alaskaDistAndCostRecovery _ => [(16,v)]
  | .payment48Dor6417 _ => [(19,v)]
  | .mortgageServicing .. => [(20,v)]
  | .benefit p book taxNet =>
    if Alt.coveredPlan p && q.purpose == .liability then
      [(22,v),(23,-book),(24,max 0 taxNet),(25,min 0 taxNet),(26,v)] ++
      (if p.definedBenefit && p.pension401andExempt && !p.multiemployer then [(27,v)] else []) ++
      (if p.qualifiedForeign then [(28,v)] else []) ++
      (if p.definedBenefit && p.postemploymentNonpension then [(29,v)] else [])
    else []
  | .unrelated511 _ => [(30,v)]
  | .depreciation168 expense deduct => [(33,v),(35,-(deduct:Int)),(39,expense)]
  | .drilling263 expense deduct =>
    if q.began>2025 then [(33,v),(36,-(deduct:Int)),(40,expense)] else []
  | .wireless197 use date cost allowed =>
    if Alt.spectrum use date then [(42,v),(43,-(allowed:Int)),(45,cost),(47,v),(48,v),(49,v)] else []
  | .otherRequired _ => [(50,v)]

def bookComponent (q : BookComparison) (i : Nat) : Int :=
  let parts := q.ledger.items.flatMap (bookEntry56A q)
  ((parts.filter (fun t => t.1==i)).map Prod.snd).sum

def bookParagraphs (q : BookComparison) : List EstimateLine :=
  let on := scopeOfBooks q
  let returnYear := on && q.purpose == .liability
  let applies := on && q.purpose != .worldwide
  let b := financialBooks q
  let neg := applies && b.cfcNext>0
  let atRow := fun i => signedLine on (bookComponent q i)
  let authority := taxLine on
  let endDep := bookComponent q 39+bookComponent q 40
  [signedLine on b.afterLoss ++ missingEstimate (!on)
      "Check the applicable statement, all period and grouping adjustments, and FSNOL vintages.",
   signedLine on q.ledger.net,atRow 2,
   taxLine (on && q.groupStatement) "Apply §451(b)(5).",
   taxLine (on && q.consolidatedReturn) "Allocate statement items to the return group.",
   atRow 5,atRow 6,atRow 7,baseLine applies b.cfcNow,baseLine neg b.cfcNext,
   baseLine neg 0,baseLine neg b.cfcNext,atRow 12,atRow 13,atRow 14,atRow 15,atRow 16,
   baseLine on q.cost1620c,baseLine on q.sharingDeductibleNow1606,
   atRow 19,atRow 20,authority "Apply anti-avoidance rules for amounts beyond reasonable servicing compensation.",
   atRow 22,atRow 23,atRow 24,atRow 25,atRow 26,atRow 27,atRow 28,atRow 29,
   atRow 30,signedLine on q.unrelated513,baseLine on q.debtFinanced514InUBTI,atRow 33,
   signedLine on (bookComponent q 35+bookComponent q 36),atRow 35,atRow 36,
   signedLine on endDep,signedLine on endDep,atRow 39,atRow 40,
   authority "Track the prescribed consequences in each property's basis.",
   atRow 42,atRow 43,atRow 45,atRow 45,authority "Track qualified spectrum under §197.",
   atRow 47,atRow 48,atRow 49,atRow 50,
   authority "Eliminate omissions and duplications under implementing guidance.",
   authority "Apply subchapter C corporate distribution and adjustment principles.",
   baseLine returnYear b.usedLoss,baseLine returnYear (lossAtOpen56A q),
   fractionLine returnYear (4*b.beforeLoss.toNat) 5,
   baseLine returnYear b.nextLoss,baseLine returnYear (-b.beforeLoss).toNat,
   authority "The Secretary issues rules including partnership treatment."]

def corporateWells (y : Nat) : BookComparison :=
  let filed := (MinimumLaw.deficit .liability).2
  let x := {filed with net := 1000000,items := [.drilling263 10000 200000],
                       fsLosses := [],priorNegativeCFC := 0,proRataCFCIncome := []}
  {began := y,purpose := .liability,ledger := x}

theorem drilling_adjustment_begins_in26 :
    let old := corporateWells 2025
    (financialBooks old).afterLoss = (Alt.income .liability old.ledger).afterLoss ∧
    (financialBooks old).afterLoss = 1000000 ∧
    (financialBooks (corporateWells 2026)).afterLoss = 810000 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
