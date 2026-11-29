import TaxLaw.ListedProperty
namespace TaxLaw.Lists
open Lean
open Investment TaxCode.Individual

structure Sheet where
  person : Subject
  ledger : Ledger
  deriving FromJson, ToJson, Repr

structure Lines where
  portfolio : Int
  otherBusinessIncome : Int
  netGain : Nat
  allowableExcessLoss : Nat
  allowedAllocableExcludingExcessLoss : Nat
  netInvestmentIncome : Nat
  exemptUnder1411e : Bool
  baseBeforeExemptions : Nat
  dollars8960 : Int
  listTests : List (Nat × Verdict)
  deriving ToJson, Repr, DecidableEq

def trace (q : Sheet) : Lines :=
  let p := q.person
  let l := q.ledger
  let groups := buckets l.entries
  let v := net l
  let details := [
    (17,read (.quantity .sum) [18,19,20] (components l)),
    (16,read (.quantity .excessIfAny) [17,21] (pair 17 21 (receipts l) (deductions l)))]
  let cap := match p with
    | .filer f agi foreign paid =>
      let m := adjusted agi foreign paid
      let amountOver := (m - A.niitThreshold f).toNat
      [(3,read (.quantity .excessIfAny) [4,5] (pair 4 5 m (A.niitThreshold f))),
       (1,read (.quantity .lesser) [2,3] (pair 2 3 v amountOver))]
    | .estate a reduction | .trust a reduction _ =>
      [(8,read (.quantity .excessIfAny) [9,10] (pair 9 10 a 15650)),
       (6,read (.quantity .lesser) [7,8] (pair 7 8 (v-reduction : Nat) (a-15650).toNat))]
    | _ => []
  ⟨groups.1,groups.2.1,groups.2.2.toNat,(-groups.2.2).toNat,l.allowedAllocable,v,
    exempt p,base p v,due p v,details ++ cap ++ [(34,read (.logic .barsAny) [35,36] (carveouts p))]⟩

theorem schedule_lines (l : Ledger) (f : Filing) (agi : Int) (foreign paid : Nat) :
    let p := Subject.filer f agi foreign paid
    let r := trace ⟨p,l⟩
    r.listTests[1]? = some (16,.resolved (.amount ⟨r.netInvestmentIncome,1⟩)) ∧
    r.listTests[3]? = some (1,.resolved (.amount ⟨r.baseBeforeExemptions,1⟩)) ∧
    r.dollars8960 = dollars r.baseBeforeExemptions := by
  simp only [trace,List.cons_append,List.nil_append,List.getElem?_cons_succ,
    List.getElem?_cons_zero,(investment_net l).2,(investment_base f agi foreign paid (net l)).2,and_self]

def illustration (signed : Int) (person : Subject) : Sheet :=
  ⟨person,⟨[⟨.receipt .interest 6500 .investment,false⟩,
     ⟨.disposition signed .investment,false⟩],500⟩⟩

def taxSheet (s : Int) (agi : Int) := illustration s (.filer .single agi 0 0)
def trustSheet (charitable : Bool) := illustration 3000 (.trust 18000 4000 charitable)

theorem excess_loss :
    (trace (taxSheet (-3000) 205000)).netGain = 0 ∧
    (trace (taxSheet (-3000) 205000)).allowableExcessLoss = 3000 ∧
    (trace (taxSheet (-3000) 205000)).dollars8960 = 114 ∧
    (trace (taxSheet 3000 205000)).dollars8960 = 190 ∧
    (trace (trustSheet false)).dollars8960 = 89 ∧ (trace (trustSheet true)).dollars8960 = 0 := by
  decide +kernel

structure Answer where
  reading : Verdict
  deriving ToJson, Repr, DecidableEq

def evaluate (q : Query) := Answer.mk (run q)

def investmentGate (swappedOrder : Bool) : Query :=
  ⟨.quantity .excessIfAny,[4,5],
    if swappedOrder then pair 5 4 200000 205000 else pair 4 5 205000 200000⟩

def fireTest (assessment transfer : Option Bool) : Query :=
  ⟨.logic .allOf,[38,39,40],⟨some true,.checks [(38,some true),(39,assessment),(40,transfer)]⟩⟩

def specialFirm (savings : Option Bool) : Query :=
  ⟨.logic .barsAny,[3,4,5],⟨some true,.checks [(3,savings),(4,none),(5,none)]⟩⟩

def computation (d : Nat) : Query :=
  ⟨.quantity .product,[1,2],⟨some true,.amounts d [(1,20),(2,1000*d)]⟩⟩

def calendarExample (e : Bool) : Query :=
  ⟨if e then .earlier else .later,[1,2],⟨some true,.dates [(1,⟨2025,12,31⟩),(2,⟨2026,1,1⟩)]⟩⟩
end TaxLaw.Lists
