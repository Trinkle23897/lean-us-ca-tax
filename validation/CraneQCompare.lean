import CraneQ.US.IRC.Section7703
import CraneQ.US.IRC.Section63
import CraneQ.US.IRC.PropertyBasis
import CraneQ.US.Forms.Form8949
import TaxLaw.CheckFederalStandard
import TaxLaw.CheckFederalSale
import TaxLaw.CheckFederalCapital
import TaxLaw.FamilyBasis

namespace CraneQCompare
open CraneQ.US.IRC CraneQ.US.Forms
open TaxLaw Lean
open TaxCode.Individual (Filing)

def federal (year : Nat) : CraneQ.Context := ⟨some .usFederal, some (.calendarYear year)⟩

def agree [DecidableEq α] [Repr α] (test : String) (result expected : α) : IO Unit := do
  unless result = expected do
    throw (IO.userError s!"{test}: found {repr result}, expected {repr expected}")

def determined : CraneQ.Outcome α → IO α
  | .determined a => pure a
  | .outsideScope why | .unresolved why => throw (IO.userError why)

def assessed : StatutoryCheck.Outcome α → IO α
  | .ordinary a | .special a => pure a
  | .outside => throw (IO.userError "outside TY2025")
  | .needs why => throw (IO.userError why)

def relationship : CheckFederalMarriage.UnionRecord → Section7703.Relationship
  | .noMarriage => .unmarried
  | .finalDivorce | .separateMaintenance => .legallySeparatedUnderQualifyingDecree
  | .marriage => .marriedWithoutQualifyingDecree

def compareMarriage : IO Nat := do
  let mut count := 0
  let timeline : List (Option California.Date) :=
    [none, some ⟨2025,1,1⟩, some ⟨2025,2,28⟩, some ⟨2025,3,1⟩, some ⟨2025,6,30⟩,
     some ⟨2025,7,1⟩, some ⟨2025,12,30⟩, some ⟨2025,12,31⟩, some ⟨2026,1,1⟩]
  for u in [CheckFederalMarriage.UnionRecord.marriage, .finalDivorce, .separateMaintenance, .noMarriage] do
    let events := if u == .marriage || u == .separateMaintenance then timeline else [none]
    for event in events do
      let died := event.any (·.year == 2025)
      let atDeath := Section7703.AssessmentTime.timeOfSpouseDeath
      let chosen := if died then atDeath else .yearClose
      let factsAt := fun t => if t == chosen then relationship u else .unresolved
      let evidence := if died then Section7703.DeathEvidence.spouseDiedDuringYear else .noSpouseDeathDuringYear
      let older ← determined (Section7703.evaluate2024 (federal 2024) evidence factsAt)
      let h := {CheckFederalMarriage.released with unionAtMeasurement := u, spouseDeath := event, children := []}
      let newer : CheckFederalMarriage.Status ← assessed (CheckFederalMarriage.marriage.run h)
      let tag := s!"§7703(a) {repr u} {repr event}"
      agree tag older.time (some chosen)
      agree tag newer.measured (if died then event.getD h.lastDay else h.lastDay)
      agree tag older.finding (if newer.marriedUnderA then .married else .treatedAsUnmarried)
      count := count + 1
  return count

def category : Filing → Section63.BasicCategory
  | .mfj => .jointReturn
  | .qss => .qualifyingSurvivingSpouse
  | .hoh => .headOfHousehold
  | _ => .other

def increase : Filing → Nat
  | .mfj | .qss => 2300
  | .hoh => 1725
  | _ => 1150

def priorPerBox : Filing → Nat
  | .single | .hoh => 1950
  | _ => 1550

def adult (bits : Nat) : CheckFederalSenior.Adult :=
  ⟨⟨if bits % 2 = 1 then 2023 else 2065,1,1⟩,.citizenSSNByDeadline,false⟩

def sight (bits : Nat) : Definitions.Sight := if bits ≥ 2 then .totallyBlind else .doesNotQualify

def nonitemizer (f : Filing) (a b : Nat) : CheckFederalStandard.Return :=
  let married := f == .mfj || f == .mfs
  let parent := f == .hoh || f == .qss
  let h : CheckFederalMarriage.Household :=
    ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,if f == .qss then some ⟨2023,6,1⟩ else none,
     if married then .marriage else .noMarriage, f != .mfj, true, 1800000, 1200000,
     if married then 184 else 0, if parent then [⟨.byBirth,.qualifyingChild,365,none,none⟩] else []⟩
  let spouse := if married then some (CheckFederalSenior.Spouse.mk (adult b) .noIncome false) else none
  let p : CheckFederalSenior.Profile :=
    ⟨h,f,.resident,adult a,none,spouse,if parent then [.qualifyingChildWithTin] else []⟩
  ⟨p,⟨14000000,0,0,0,0⟩,14000000,false,sight a,sight b,false,false,none,⟨0,0,0,0,0,0⟩⟩

open CheckFederalStandard CheckFederalSenior in
/-- Compare both years holding eligibility, status and qualifying age/sight counts fixed.
    CraneQ takes the 2024 additional amount as an established dollar input. -/
theorem standard_years (x : CheckFederalStandard.Return)
    (usable : useStandard x) (unlimited : dependent x.persons = false) :
    let p := x.persons
    let u := additionUnits p.taxpayer (close p) x.sightAtCloseOrDeath + spouseUnits x
    let per := if married p || p.filing == .qss then 1550 else 1950
    ∃ v, Section63.standard2024 (federal 2024) (some .ordinary) (some (category p.filing))
          (some (u * per)) = .determined v ∧ standard x = 100 * (v + increase p.filing + 50 * u) := by
  have bases (f : Filing) :
      ∃ b, Section63.basic2024 (federal 2024) (some .ordinary) (some (category f)) = .determined b ∧
        baseCents f = 100 * (b + increase f) := by
    cases f with
    | single | mfs => exact ⟨14600, rfl, rfl⟩
    | hoh => exact ⟨21900, rfl, rfl⟩
    | mfj | qss => exact ⟨29200, rfl, rfl⟩
  obtain ⟨b, earlier, later⟩ := bases x.persons.filing
  simp only [Section63.standard2024, earlier, standard, basic, usable, unlimited, later,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  split <;> omega

def standardCents (x : CheckFederalStandard.Return) : IO Nat := do
  let result : CheckFederalStandard.Result ← assessed (CheckFederalStandard.taxable.run (.individual x))
  match result with
  | .individual a => return a.standardCents
  | .entity _ => throw (IO.userError "Expected individual §63 result")

def compareStandard : IO (Nat × Nat) := do
  let mut bases := 0
  let mut totals := 0
  for f in [Filing.single, .mfs, .hoh, .mfj, .qss] do
    let c := some (category f)
    let oldBase ← determined (Section63.basic2024 (federal 2024) (some .ordinary) c)
    agree s!"§63 basic {repr f}" (← standardCents (nonitemizer f 0 0)) (100 * (oldBase + increase f))
    bases := bases + 1
    for a in [0:4] do
      let spouseOptions := if f == .mfj || f == .mfs then 4 else 1
      for b in [0:spouseOptions] do
        let units := a % 2 + a / 2 + b % 2 + b / 2
        let supplied := some (units * priorPerBox f)
        let q ← determined (Section63.standard2024 (federal 2024) (some .ordinary) c supplied)
        let actual ← standardCents (nonitemizer f a b)
        agree s!"§63 standard {repr f} {a}/{b}" actual (100 * (q + increase f + 50 * units))
        totals := totals + 1
  return (bases, totals)

def acquisition (cost additions : Nat) : CheckFederalSale.Title :=
  ⟨.cost cost 0 0, ⟨additions, additions⟩, ⟨0,0⟩, .other, true, ⟨0,0⟩⟩

def donated (b : Wealth.Basis) : CheckFederalSale.Title :=
  ⟨.statutory ⟨b.gain, b.loss⟩, ⟨0,0⟩, ⟨0,0⟩, .other, true, ⟨0,0⟩⟩

/-- A 2023 outright gift with no gift tax payable or later adjustment.
    The donor's annual exclusion is already used. -/
def received (basis market : Nat) : IO CheckFederalSale.Title := do
  match Disposition.giftBasis false ⟨20230601,market,false,.gift (some basis) market 0⟩ with
  | .dual b => return donated b
  | _ => throw (IO.userError "Expected §1015 gift basis")

def cashSale (title : CheckFederalSale.Title) (amount : Nat) : CheckFederalSale.Transaction :=
  ⟨title, ⟨amount,0,0,0,0,0,0,0,0⟩, none, .full⟩

def sold (title : CheckFederalSale.Title) (amount : Nat) : IO CheckFederalSale.Result := do
  let r : CheckFederalSale.Result ← assessed (CheckFederalSale.sale.run (.disposition (cashSale title amount)))
  agree "basis denominator" r.denominator 1
  agree "net proceeds" r.realizedCents (amount : Int)
  return r

def signed (r : CheckFederalSale.Result) : Int := (r.gainNumeratorCents : Int) - r.lossNumeratorCents

open CheckFederalSale in
def agreesOnSale (q : PropertyBasis.BasisFacts) (t : Title) (p : Nat) : Prop :=
  let r := compute (cashSale t p)
  sale.run (.disposition (cashSale t p)) = .ordinary r ∧ r.denominator = 1 ∧
  PropertyBasis.adjusted2024 (federal 2024) q = .determined ⟨r.gainBasisNumeratorCents,r.lossBasisCents⟩ ∧
  PropertyBasis.realized2024 (federal 2024) (some p) q = .determined (signed r)

open CheckFederalSale in
theorem compare_cash (q : PropertyBasis.BasisFacts) (t : Title) (p : Nat)
    (ok : supported (cashSale t p))
    (ordered : (adjusted t).loss ≤ (adjusted t).gain)
    (basis : PropertyBasis.adjusted2024 (federal 2024) q =
      .determined ⟨(adjusted t).gain, (adjusted t).loss⟩) : agreesOnSale q t p := by
  have answer : sale.run (.disposition (cashSale t p)) = .ordinary (compute (cashSale t p)) := by
    change run (.disposition (cashSale t p)) = .ordinary (compute (cashSale t p))
    simp [run, ok]
  refine ⟨answer, rfl, ?_, ?_⟩
  · simpa [cashSale, compute, share] using basis
  have common (b : Nat) : Section1001.realized2024 (federal 2024) (some p) (.common b) =
      .determined ((p : Int) - b) := by rfl
  simp only [PropertyBasis.realized2024, basis, common]
  simp [signed, compute, cashSale, realized, share, denominator]
  split <;> grind

open CheckFederalSale in
theorem purchase_agrees (c a p : Nat) :
    agreesOnSale (.ordinaryPurchase (some c) (some a)) (acquisition c a) p := by
  apply compare_cash
  · simp [supported, cashSale, acquisition, originOK, proceedsOK, purchase, adjusted]
  · simp [adjusted, acquisition, purchase]
  · change CraneQ.Outcome.determined (PropertyBasis.AdjustedBasis.mk (c + a) (c + a)) = _
    simp [adjusted, acquisition, purchase]

open CheckFederalSale in
theorem gift_agrees (b v p : Nat) :
    ∃ k, Disposition.giftBasis false ⟨20230601,v,false,.gift (some b) v 0⟩ = .dual k ∧
      agreesOnSale (.outrightGift (some b) (some v)) (donated k) p := by
  refine ⟨⟨b, min b v⟩, ?_, ?_⟩
  · simp [Disposition.giftBasis, Wealth.gifted]
  apply compare_cash
  · simp [supported, cashSale, donated, originOK, proceedsOK, purchase, adjusted, Nat.min_le_left]
  · simp [adjusted, donated, purchase, Nat.min_le_left]
  · change CraneQ.Outcome.determined (PropertyBasis.AdjustedBasis.mk b (min b v)) = _
    simp [adjusted, donated, purchase]

def cents : List Nat :=
  [0,1,2,49,50,99,100,101,7500,800000,900000,1000000,9000000,9500000,10000000]

def compareSales : IO (Nat × Nat × Nat) := do
  let mut common := 0
  let mut adjusted := 0
  let mut realized := 0
  for b in cents do
    for v in cents do
      let plain ← determined (Section1001.realized2024 (federal 2024) (some v) (.common b))
      agree s!"§1001 {b}/{v}" (signed (← sold (acquisition b 0) v)) plain
      common := common + 1
      let gift ← received b v
      let events := [(PropertyBasis.BasisFacts.ordinaryPurchase (some b) (some v), acquisition b v),
        (.outrightGift (some b) (some v), gift)]
      for (q, title) in events do
        let basis ← determined (PropertyBasis.adjusted2024 (federal 2024) q)
        let g := basis.gainCents
        let l := basis.lossCents
        let summary ← sold title b
        agree s!"§1011 {repr q}" (summary.gainBasisNumeratorCents, summary.lossBasisCents) (g, l)
        adjusted := adjusted + 1
        for p in (cents ++ [g-1,g,g+1,l-1,l,l+1,(l+g)/2]).eraseDups do
          let prior ← determined (PropertyBasis.realized2024 (federal 2024) (some p) q)
          agree s!"§1011 sale {repr q} at {p}" (signed (← sold title p)) prior
          realized := realized + 1
  return (common,adjusted,realized)

def row (d e : Nat) (g : Int) (longPeriod : Bool) : CheckFederalCapital.Entry :=
  .dated ⟨2024,4,3⟩ ⟨2025,4,if longPeriod then 4 else 3⟩ (100*d) (100*e) (100*g)

theorem dollars_and_cents (d e : Nat) (g : Int) (longPeriod : Bool) :
    ∃ h, Form8949.columnH2024 (federal 2024) (some d) (some e) (some g) = .determined h ∧
      (row d e g longPeriod).amount = 100*h := by
  refine ⟨(d : Int) - e + g, rfl, ?_⟩
  simp only [row, CheckFederalCapital.Entry.amount]
  omega

def compare8949 : IO Nat := do
  let mut n := 0
  let dollars : List Nat := [0, 1, 99, 100, 8999, 9000, 9001, 10000, 15001]
  for d in dollars do
    for e in dollars do
      let offset := (e : Int) - d
      for g in ([-2000, -1, 0, 1, 2000, offset-1, offset, offset+1] : List Int).eraseDups do
        let h ← determined (Form8949.columnH2024 (federal 2024) (some d) (some e) (some g))
        for longPeriod in [false,true] do
          let book : CheckFederalCapital.Books := ⟨.individual .single, [row d e g longPeriod]⟩
          let current : CheckFederalCapital.Annual ← assessed (CheckFederalCapital.capital.run book)
          let a := current.gross
          let st := (a.shortGains : Int) - a.shortLosses
          let lt := (a.longGains : Int) - a.longLosses
          let split : Int × Int := if longPeriod then (0, 100*h) else (100*h, 0)
          agree s!"8949 d={d} e={e} g={g} long={longPeriod}" (st,lt) split
          n := n + 1
  return n

/-- Exercise scope checks independently of arithmetic comparisons. -/
def kind : CraneQ.Outcome α → String
  | .determined _ => "determined"
  | .unresolved _ => "unresolved"
  | .outsideScope _ => "outside"

def complete (ctx : CraneQ.Context) : List String :=
  [kind (Section7703.evaluate2024 ctx .noSpouseDeathDuringYear (fun _ => .unmarried)),
   kind (Section63.basic2024 ctx (some .ordinary) (some .other)),
   kind (Section63.standard2024 ctx (some .ordinary) (some .other) (some 0)),
   kind (Section1001.realized2024 ctx (some 10) (.common 1)),
   kind (PropertyBasis.adjusted2024 ctx (.ordinaryPurchase (some 1) (some 0))),
   kind (PropertyBasis.realized2024 ctx (some 10) (.outrightGift (some 1) (some 0))),
   kind (Form8949.columnH2024 ctx (some 10) (some 1) (some 0))]

def boundaries (ctx : CraneQ.Context) : List String :=
  [kind (Section7703.evaluate2024 ctx .unresolved (fun _ => .unresolved)),
   kind (Section63.basic2024 ctx none none),
   kind (Section63.standard2024 ctx (some .ordinary) (some .other) none),
   kind (Section1001.realized2024 ctx none (.common 0)),
   kind (PropertyBasis.adjusted2024 ctx (.ordinaryPurchase (some 1) none)),
   kind (PropertyBasis.realized2024 ctx none (.outrightGift (some 1) (some 0))),
   kind (Form8949.columnH2024 ctx (some 0) (some 0) none)]

def checks : IO Json := do
  let m ← compareMarriage
  let (b,s) ← compareStandard
  let (p,a,r) ← compareSales
  let h ← compare8949
  let shared := Json.mkObj [
    ("Section7703.evaluate2024", toJson m), ("Section63.basic2024", toJson b),
    ("Section63.standard2024", toJson s), ("Section1001.realized2024", toJson p),
    ("PropertyBasis.adjusted2024", toJson a), ("PropertyBasis.realized2024", toJson r),
    ("Form8949.columnH2024", toJson h)]
  let current := complete (federal 2025)
  let incomplete := boundaries (federal 2024)
  agree "TY2025 scope" current (List.replicate 7 "outside")
  agree "TY2024 missing facts" incomplete (List.replicate 7 "unresolved")
  agree "dual §1001 basis" (kind (Section1001.realized2024 (federal 2024) (some 900000)
    .differentGainAndLossBases)) "outside"
  agree "deduction exceptions" (kind (Section63.basic2024 (federal 2024) (some .specialTreatment)
    (some .other))) "outside"
  let separated : CheckFederalMarriage.Status ← assessed (CheckFederalMarriage.marriage.run CheckFederalMarriage.released)
  agree "§7703(a) versus (b)" (separated.marriedUnderA, separated.marriedWhenBInvoked) (true, false)
  let gift ← received 10000000 9000000
  let amounts ← [8999999,9500000,10000001].mapM (fun p => signed <$> sold gift p)
  agree "§1015 dual-basis interval in cents" amounts [-1,0,1]
  let rounded ← determined (Form8949.columnH2024 (federal 2024) (some 2) (some 1) (some 0))
  let exactRow : CheckFederalCapital.Entry := .dated ⟨2024,4,3⟩ ⟨2025,4,4⟩ 150 149 0
  agree "8949 rounded columns versus exact cents" (rounded * 100, exactRow.amount) (100, 1)
  let writer : CheckFederalCapital.Annual ← assessed
    (CheckFederalCapital.capital.run ⟨.individual .single, [.shortEntry (-1000)]⟩)
  agree "§1234(b) signed option loss" writer.gross.shortLosses 1000
  return Json.mkObj [("shared",shared), ("total",toJson (m+b+s+p+a+r+h)),
    ("section63YearChanges",toJson (b+s)), ("outside2025",toJson current.length),
    ("unresolved2024",toJson incomplete.length), ("otherBoundaries",toJson 3),
    ("giftEdgeCents",toJson amounts), ("roundedAndExact8949Cents",toJson [100*rounded,exactRow.amount]),
    ("writtenOptionShortLossCents",toJson writer.gross.shortLosses)]

#print axioms standard_years
#print axioms compare_cash
#print axioms purchase_agrees
#print axioms gift_agrees
#print axioms dollars_and_cents

end CraneQCompare

def main : IO Unit := do
  IO.println (← CraneQCompare.checks).compress
