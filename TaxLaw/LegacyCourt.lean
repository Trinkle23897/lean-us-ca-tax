import TaxLaw.DomicileElection
namespace TaxLaw.Legacy
open SourceReading Lean

structure Venue where
  probateCounty : Option Nat
  residenceAtEvent : Option Nat
  realPropertyCounties : List Nat
  personalPropertyCounties : List Nat
  invokedInOrder : List Nat
  deriving Repr, ToJson, FromJson
def candidatePlaces (p : Venue) :=
  (if p.realPropertyCounties.isEmpty then p.personalPropertyCounties else p.realPropertyCounties).eraseDups
def venues (z : Venue) : List Nat × Bool :=
  let all := candidatePlaces z
  match z.invokedInOrder.find? all.contains with
  | none => (all,false)
  | some p => ([p],all.length > 1)
def underProbate : Article "CA:14000" :=
  ⟨direct (fun t : Venue => t.probateCounty.isSome) (fun t => (t.probateCounty,"any estate tax question"))⟩
def noProbate : Article "CA:14001" :=
  ⟨direct (fun t : Venue => t.probateCounty.isNone && t.residenceAtEvent.isSome) Venue.residenceAtEvent⟩
def firstInvoked : Article "CA:14002" :=
  ⟨direct (fun t : Venue => t.residenceAtEvent.isNone) venues⟩
def localCourt : Article "CA:16880" :=
  ⟨direct (fun t : Venue => t.residenceAtEvent.isSome) Venue.residenceAtEvent⟩
def outsideCourt : Article "CA:16881" := ⟨firstInvoked.rule⟩
theorem real_first (v : Venue) (h : v.realPropertyCounties.isEmpty = false) (p : List Nat) :
    venues {v with personalPropertyCounties := p} = venues v := by
  simp only [venues,candidatePlaces,h, Bool.false_eq_true,↓reduceIte]

inductive CivilMatter where | judgments | retrial | appeal | attachment | execution | commencement | other
  deriving DecidableEq
def civilRules (v : CivilMatter × Bool × Bool) :=
  v.1 != .commencement && v.1 != .other && v.2.1 && !v.2.2
def governed : Article "CA:14010" := ⟨direct civilRules (fun _ => "Code of Civil Procedure")⟩
def skipProcedure : Article "CA:16890" := ⟨governed.rule⟩
def relief : Article "CA:14011" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2) (fun _ => "inconsistent statutory relief preserved for state")⟩
def limitations : Article "CA:14012" :=
  ⟨direct (fun z : CivilMatter × Bool => z.1 == .commencement && z.2)
    (fun _ => "civil commencement limits displaced on covered enforcement proceedings")⟩
def noCourtCharge : Article "CA:14013" :=
  ⟨direct (fun _ : Bool × Bool × Bool => true) (fun (controller,state,coveredAct) =>
    (controller && coveredAct,controller || state))⟩ -- free, no undertaking

def hearings : Article "CA:14201" :=
  ⟨direct (fun toDetermineTax : Bool => toDetermineTax) (fun _ => "Controller may hold anywhere at any time")⟩
def referees : Article "CA:14202" :=
  ⟨direct (fun q : Bool × Bool => q.1) (fun (_,reasonToBelieveUsefulKnowledge) =>
       ("superior court referee powers",reasonToBelieveUsefulKnowledge))⟩
def attendance : Article "CA:14203" :=
  ⟨direct (fun v : Bool × Bool × Bool => v.1 || v.2.1 || v.2.2)
     (fun _ => "may subpoena witness, books, papers or to determine amount")⟩
def compel : Article "CA:14204" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1 && q.2.1)
       (fun (_,_,countyOfHearing) => ("superior court may compel",countyOfHearing))⟩
def examine : Article "CA:14205" :=
  ⟨direct (fun v : Bool × Bool => v.1 && v.2) (fun _ => "Controller may examine and take sworn testimony")⟩
def fees : Article "CA:14206" :=
  ⟨direct (fun v : Bool × Nat × Nat => v.1) (fun (_,fixedByController,travelAndOther) =>
       ("administration",fixedByController+travelAndOther))⟩
end TaxLaw.Legacy
