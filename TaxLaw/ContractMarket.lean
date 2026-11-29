import TaxLaw.GainsLedger

namespace TaxLaw.Markets
open SourceReading Lean

inductive Instrument where
  | regulatedFuture (dailySettlement qualifiedExchange : Bool)
  | currency (requiresDeliveryOrCurrencySettlement tradedViaRegulated interbank armLengthInterbankPrice : Bool)
  | listedOption (qualifyingExchange equityOrNarrow dealerWritingOrBuyingInBusiness : Bool)
  | securitiesFuture (dealerOrdinaryAndQualified : Bool)
  | swapOrSimilar | other
  deriving DecidableEq, Repr, ToJson, FromJson
def section1256 : Instrument → Bool
  | .regulatedFuture settled exchange => settled && exchange
  | .currency settled listed interbank price => settled && listed && interbank && price
  | .listedOption listed stock dealer => listed && (!stock || dealer)
  | .securitiesFuture dealer => dealer
  | _ => false
def dealerPosition : Instrument → Bool
  | .listedOption true true true | .securitiesFuture true => true
  | _ => false

structure Contract where
  kind : Instrument
  bonaFideIdentifiedHedge : Bool
  syndicate : Bool
  validMixedStraddleElection : Bool
  otherwiseOrdinary : Bool
  limitedPartnerOrEntrepreneur : Bool
  yearEndMarkOrExitSinceOpening : Int
  includedOnPriorMarks : Int
  deriving Repr, ToJson, FromJson
def mark (x : Contract) :=
  section1256 x.kind && !x.validMixedStraddleElection &&
    (!x.bonaFideIdentifiedHedge || x.syndicate)
def increment (x : Contract) := x.yearEndMarkOrExitSinceOpening-x.includedOnPriorMarks

-- Aggregate §1256 capital amounts before the split. Round for
-- the annual return only. Whole dollars times 40% never tie.
def fortySixty (n : Int) : Entry :=
  let st := (2*n+2)/5
  {capital := ⟨st,n-st⟩}
def marked (x : Contract) : Entry :=
  let n := increment x
  if x.otherwiseOrdinary then {ordinary := n}
  else if dealerPosition x.kind && x.limitedPartnerOrEntrepreneur then categorized false n
  else fortySixty n
def mtm : Article "US:1256" := ⟨direct mark marked⟩
theorem prior_year_once (x : Contract) :
    (marked x).net + x.includedOnPriorMarks = x.yearEndMarkOrExitSinceOpening := by
  unfold marked; split <;> simp only [Entry.net,categorized,fortySixty,increment] <;> grind
theorem split_signed (n : Int) :
    (fortySixty n).net = n ∧ (fortySixty (-n)).capital.short = -(fortySixty n).capital.short ∧
    (fortySixty (5*n)).capital.long = 3*n := by simp only [fortySixty,Entry.net]; omega

-- §1234 for a capital investment. Writer closing transactions and
-- lapses are short-term. An exercised call premium rolls into cost.
structure OptionExit where
  writtenNondealer : Bool
  underlyingCapital : Bool
  excludedFrom1234 : Bool
  premium : Nat
  opened : California.Date
  terminated : California.Date
  closingAmount : Nat
  lapsed : Bool
  deriving Repr, ToJson, FromJson
def optionGain (x : OptionExit) : Int :=
  let cash := if x.lapsed then 0 else x.closingAmount
  if x.writtenNondealer then (x.premium:Int)-cash else (cash:Int)-x.premium
def exit (x : OptionExit) : Entry :=
  if x.writtenNondealer then categorized false (optionGain x)
  else if x.underlyingCapital then categorized (laterYear x.opened x.terminated) (optionGain x)
  else {ordinary := optionGain x}
def optionClosing : Article "US:1234" := ⟨direct (fun x => !x.excludedFrom1234) exit⟩

def terminationCapital (propertyCapital rightOtherThanSecurityFuture capital1256 retirementOfDebt : Bool) :=
  !retirementOfDebt && ((propertyCapital && rightOtherThanSecurityFuture) || capital1256)
def extinguished : Article "US:1234A" :=
  ⟨direct (fun _ => true) (fun p : Bool × Bool × Bool × Bool => terminationCapital p.1 p.2.1 p.2.2.1 p.2.2.2)⟩
def securitiesExit (sell capital longer special1233Or1092 inventoryHedgeOrdinary : Bool) (n : Int) : Option Entry :=
  if special1233Or1092 || inventoryHedgeOrdinary then none
  else some (if capital then categorized (!sell && longer) n else {ordinary := n})
def singleStockFutures : Article "US:1234B" :=
  ⟨direct (fun _ => true) (fun p : Bool × Bool × Bool × Bool × Bool × Int =>
    securitiesExit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)⟩

-- Return denial predicates, not a presumption of the converse.
def dealerRestrictions (identifiedOnPurchase everIdentified heldForCustomersAfter bank582 : Bool) :=
  (!(identifiedOnPurchase && !heldForCustomersAfter),everIdentified && !bank582)
def dealers : Article "US:1236" :=
  ⟨direct (fun _ => true) (fun x : Bool × Bool × Bool × Bool =>
    dealerRestrictions x.1 x.2.1 x.2.2.1 x.2.2.2)⟩

theorem writer_lapse (x : OptionExit) (w : x.writtenNondealer) (l : x.lapsed) :
    (exit x).capital.short = x.premium ∧ (exit x).capital.long = 0 := by
  simp [exit,w,categorized,optionGain,l]
theorem no_debt_conversion (a b c : Bool) : terminationCapital a b c true = false := by
  simp [terminationCapital]
end TaxLaw.Markets
