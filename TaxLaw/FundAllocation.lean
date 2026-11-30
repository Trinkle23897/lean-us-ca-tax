import TaxLaw.FundOperation
namespace TaxLaw.Checkoff
open SourceReading Procedure Merchants Lean
def Fund.program : Fund → String
 | .seniors => "Commission and Department of Aging"
 | .dementia => "Public Health dementia program"
 | .endangered => "Fish and Wildlife, Fish and Game §1771"
 | .breast => "UC breast cancer program"
 | .firefighters => "California Fire Foundation"
 | .food => "Social Services emergency food"
 | .officers => "CHP for memorial commission"
 | .cancer => "UC regents cancer grants"
 | .supplies => "Social Services school supplies"
 | .parks => "Parks and Recreation passes and preservation"
 | .coast => "California Coastal Commission grants"
 | .animals => "Food and Agriculture"
 | .advocacy => "California Senior Legislature"
 | .wildlife => "Fish and Wildlife rehabilitation"
 | .mental => "CHP for NAMI California"
 | .als => "Public Health for ALS Association Golden West"
 | .pediatric => "UC regents pediatric cancer grants and education"
 | .parkinson => "Public Health for Richard Paul Hemann program"
def aggregateFor (f : Fund) (gs : List Gift) := total (gs.filter (fun x => x.selected==f))
def transferRule (f : Fund) := onFacts (fun q : List Gift × Nat =>
  let (collectedValidDesignations,proposedTransfer) := q
  (f.code, f.program, decide (proposedTransfer ≤ aggregateFor f collectedValidDesignations)))
def continuous : Fund → Bool
  | .seniors | .firefighters | .officers | .parks => false
  | _ => true
def expenseMeets (f : Fund) (balance admin promotion : Nat) : Bool :=
 match f with
 | .breast | .pediatric => 20*(admin+promotion) ≤ balance
 | .mental => 20*admin ≤ balance
 | .als | .food => admin == 0
 | .supplies => admin == 0 && promotion == 0
 | .animals => 20*admin ≤ balance && 20*promotion ≤ balance
 | .advocacy => 10*promotion ≥ balance
 | _ => true
theorem separate_caps (n : Nat) (h : n>0) :
  expenseMeets .animals (20*n) n n ∧ expenseMeets .pediatric (20*n) n n=false := by
  simp [expenseMeets]; omega
structure Cost where
  transferred : Nat
  administrationByBoardAndController : Nat
  allocatedToProgram : Nat
  programAdministration : Nat
  promotion : Nat
  separatelyAppropriated : Bool
def canFund (f : Fund) (q : Cost) :=
  (continuous f || q.separatelyAppropriated) &&
  q.allocatedToProgram+q.administrationByBoardAndController ≤ q.transferred &&
  q.programAdministration+q.promotion ≤ q.allocatedToProgram &&
  expenseMeets f q.allocatedToProgram q.programAdministration q.promotion
def grantRule (f : Fund) := direct (canFund f) (fun q => (f.program,q.allocatedToProgram))
def seniorMoney (balance : Nat) (financeAdjusted : Option Nat) :=
  let tacc := min balance (financeAdjusted.getD 80000)
  (tacc,balance-tacc)
theorem aging_conserves (n : Nat) (adj : Option Nat) :
 (seniorMoney n adj).1 + (seniorMoney n adj).2 = n := by
   simp [seniorMoney]
   omega
def seniorProgram : Article "CA:18773" :=
  ⟨direct (fun q : Nat × Option Nat × Bool => q.2.2)
   (fun (netOfReimbursements,cap,_appropriated) => seniorMoney netOfReimbursements cap)⟩
def researchIntent (f : Fund) :=
 onFacts (fun _ : Unit => (f.program,"Legislative intent for systematic research."))
def inclusiveResearch (f : Fund) :=
 direct (fun coveredSubjectAndExpenditure : Bool => coveredSubjectAndExpenditure)
   (fun _ => (f.program,"Included within research. Nonexclusive."))
def addsTo (f : Fund) :=
 onFacts (fun otherSourceReplaced : Bool => (f.program,!otherSourceReplaced))
def account400 : Article "CA:18772" :=
  ⟨transferRule .seniors⟩
def account401 : Article "CA:18764" :=
  ⟨transferRule .dementia⟩
def account403 : Article "CA:18742" :=
  ⟨transferRule .endangered⟩
def account405 : Article "CA:18794" :=
  ⟨transferRule .breast⟩
def account406 : Article "CA:18802" :=
  ⟨transferRule .firefighters⟩
def account407 : Article "CA:18852" :=
  ⟨transferRule .food⟩
def account408 : Article "CA:18806" :=
  ⟨transferRule .officers⟩
def account413 : Article "CA:18862" :=
  ⟨transferRule .cancer⟩
def account422 : Article "CA:18896" :=
  ⟨transferRule .supplies⟩
def account423 : Article "CA:18900.2" :=
  ⟨transferRule .parks⟩
def account424 : Article "CA:18746" :=
  ⟨transferRule .coast⟩
def account431 : Article "CA:18901.9.1" :=
  ⟨transferRule .animals⟩
def account438 : Article "CA:18731" :=
  ⟨transferRule .advocacy⟩
def account439 : Article "CA:18749.1" :=
  ⟨transferRule .wildlife⟩
def account445 : Article "CA:18857.1" :=
  ⟨transferRule .mental⟩
def account447 : Article "CA:18883" :=
  ⟨transferRule .als⟩
def account448 : Article "CA:18721" :=
  ⟨transferRule .pediatric⟩
def account449 : Article "CA:18701" :=
  ⟨transferRule .parkinson⟩
def program401 : Article "CA:18765" :=
  ⟨grantRule .dementia⟩
def program405 : Article "CA:18795" :=
  ⟨grantRule .breast⟩
def program406 : Article "CA:18803" :=
  ⟨grantRule .firefighters⟩
def program407 : Article "CA:18853" :=
  ⟨grantRule .food⟩
def program408 : Article "CA:18807" :=
  ⟨grantRule .officers⟩
def program413 : Article "CA:18863" :=
  ⟨grantRule .cancer⟩
def program422 : Article "CA:18897" :=
  ⟨grantRule .supplies⟩
def program423 : Article "CA:18900.3" :=
  ⟨grantRule .parks⟩
def program424 : Article "CA:18747" :=
  ⟨grantRule .coast⟩
def program431 : Article "CA:18901.9.2" :=
  ⟨grantRule .animals⟩
def program438 : Article "CA:18732" :=
  ⟨grantRule .advocacy⟩
def program439 : Article "CA:18749.2" :=
  ⟨grantRule .wildlife⟩
def program445 : Article "CA:18857.2" :=
  ⟨grantRule .mental⟩
def program447 : Article "CA:18884" :=
  ⟨grantRule .als⟩
def program448 : Article "CA:18722" :=
  ⟨grantRule .pediatric⟩
def program449 : Article "CA:18702" :=
  ⟨grantRule .parkinson⟩
def additional403 : Article "CA:18743" :=
  ⟨addsTo .endangered⟩
def additional407 : Article "CA:18854" :=
  ⟨addsTo .food⟩
def system401 : Article "CA:18761" :=
  ⟨researchIntent .dementia⟩
def includes401 : Article "CA:18762" :=
  ⟨inclusiveResearch .dementia⟩
def system405 : Article "CA:18791" :=
  ⟨researchIntent .breast⟩
def includes405 : Article "CA:18792" :=
  ⟨inclusiveResearch .breast⟩
def system447 : Article "CA:18881" :=
  ⟨researchIntent .als⟩
end TaxLaw.Checkoff
