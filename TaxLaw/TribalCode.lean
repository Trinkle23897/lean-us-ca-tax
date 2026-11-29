import TaxLaw.TribalInvestor
namespace TaxLaw.Tribal
open Lean
open SourceReading

inductive Case where
  | use (s : Inquiry)
  | threshold (gross : Nat) (factory : Factory)
  | employmentOn (original : Date) (year : TestingYear)
  | financing (s : Financing) (yearInterestReceivedOrAccrued : Nat)
  | volume (f : Allocation)
  deriving Repr,FromJson,ToJson

inductive Result where
  | status (r : Action)
  | proceeds (net forManufacturing forLandAndControl : Nat)
  | yearResult (r : EndResult)
  | issued (r : Route) (privateActivity small no146 stateAndInstrumentalities141 : Bool)
      (exempt103 : Option Bool)
  | fitsAward (valid : Bool)
  | review
  deriving Repr,ToJson,DecidableEq

def determine : Case → Result
  | .use q => .status (inquiry q)
  | .threshold gross x => if proper gross x then
      .proceeds (net gross x) (used (net gross x) x) (landed x) else .review
  | .employmentOn d y => .yearResult (employment d y)
  | .financing x yr =>
    if !(original x.obligation).valid || !x.obligation.current.valid ||
       x.obligation.current.year > yr || (original x.obligation).year ≤ 2010 ||
       (original x.obligation).stamp > x.obligation.current.stamp ||
       x.obligation.uses.proceeds == 0 ||
       (x.obligation.original.isSome != x.obligation.refunded.isSome)
    then .review else
    match route x with
    | .review | .notEligibleIssuer => .review
    | r => .issued r (treatedPrivate x) (treatedSmall x)
      (section146Inapplicable x) (r == .development) (right103 x yr)
  | .volume q => .fitsAward (available q)

def status7871 : Article "US:7871" := ⟨direct (fun _ => true) determine⟩

-- Treatment of all listed gifts is retained in the expanded model.
theorem gift_purpose (q : Inquiry)
    (ok : q.purpose = .contribution170 ∨ q.purpose = .estate2055 ∨
          q.purpose = .estate2106a2 ∨ q.purpose = .gift2522) :
    determine (.use q) = .status .treatAsStateForThisPurpose ↔ resolved q.issuer = some true := by
  simp only [determine,Result.status.injEq,covered_purposes]
  rcases ok with a | a | a | a <;> simp [a,excise]

def government : Government := .native false (some true)
def exampleUse (kind : Reference) (determination : Option Bool) : Case :=
  .use ⟨.subdivision (some true) determination,kind,true,.noncustomary⟩

def expense : Expenditure := ⟨1,9500000,.tangibleManufacturing,true,false,true,true,true,true,true,true⟩
def facility : Factory := ⟨0,[expense,{expense with
                                key := 2, proceeds := 500000, use := .other,
                                ownedByOrOnBehalfOfIssuer := false}],[],true,true,true⟩

def manufacturing (balance : Nat) : Holding :=
  let debt := {Alt.airport 2021 false with
               stateLocalDebt := false, uses := Alt.selectExample false,
               purpose := .unqualified, meets146and147WhichApply := false}
  let deal : Financing :=
    ⟨government,debt,.noncustomary,false,some facility,none,true,true,[employmentCase balance]⟩
  ⟨deal,some false,120000,true⟩

def ted (gaming outside : Bool) : Holding :=
  let award : Allocation := ⟨true,true,12000000,1988000000,2000000,10000000⟩
  let doc : Designation := ⟨true,award,gaming,false,outside⟩
  let debt := {Alt.airport 2025 false with
               stateLocalDebt := false, meets146and147WhichApply := false,
               interest := 80000}
  let deal : Financing := ⟨government,debt,.noncustomary,false,none,some doc,true,true,[]⟩
  ⟨deal,some false,120000,true⟩

set_option maxRecDepth 8000 in
theorem designation_and_cure :
    route (ted false false).bond = .development ∧
    route (ted true false).bond = .barred ∧ route (ted false true).bond = .barred ∧
    route (manufacturing 2000000).bond = .specialPrivate ∧
    right103 (manufacturing 2000000).bond 2025 = some true ∧
    right103 (manufacturing 2000001).bond 2025 = some false := by decide +kernel
end TaxLaw.Tribal
