import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalShortReport
import TaxLaw.CheckFederalWashEvents

namespace TaxLaw.CheckFederalShortSales
open Lean StatutoryCheck

open California (Date)
open CheckFederalShortPositions
open CheckFederalShortPeriods
open CheckFederalShortClosing
open CheckFederalShortReport
open CheckFederalShortWorthlessness (Event measure interim gain)
open CheckFederalEnergyCosts (calendar)

def provisional (t : Trade) (i j : Inventory) : Result :=
  .pending (CheckFederalShortArbitrage.during t.seller t.year true i.resets)
    (CheckFederalShortArbitrage.during t.seller t.year true j.resets)

-- No gain yet. Disposed holdings can already be affected. The
-- capital column assumes no future married-put exception. The
-- ordinary column assumes an eventual close after day 20.
def conditionalDealer (t : Trade) :=
  t.seller.dealer1236 && t.seller.property.dealerStock &&
    t.seller.opened.stamp > 19571231 && !t.seller.position1092b

def pending (t : Trade) : Outcome Result :=
  let s := t.seller
  let d := t.year.last
  if !s.holdings.any (fun l => l.disposed.any (t.year.includes ·)) ||
      s.position1092b || s.property == .other then .ordinary (.pending [] [])
  else match candidates s d with
    | none => .needs identity
    | some xs =>
      let i := pools s d true (put t.contract) false xs
      let j := if conditionalDealer t then pools s d false (put t.contract) false xs else {}
      .ordinary (provisional t i j)

noncomputable def intervening (t : Trade) : Outcome Result :=
  let s := t.seller
  let d := t.year.last
  if s.property ≠ .other ∧ s.position1092b = false ∧
      s.holdings.any (fun l => l.disposed.any (t.year.includes ·)) then
    match substantial s d with
    | none => .needs identity
    | some xs =>
      .ordinary (provisional t (quantities s d true (put t.contract) false xs)
        (if conditionalDealer t then quantities s d false (put t.contract) false xs else {}))
  else .ordinary (.pending [] [])

theorem waiting (t : Trade) : pending t = intervening t := by
  simp only [pending,intervening,match_all,quantity_limits]
  grind

def direct : Contract → Bool
  | .shortSale => true
  | _ => false

def forced (t : Trade) (e : Event) : Realization :=
  let term := ordinaryTerm t.contract e.heldFromIfClosed e.day
  ⟨e.day,⟨gain e,e.deliveredCapitalIfClosed,term,none,none⟩,false,some (measure e.assessment)⟩

def taxableWorthlessness (t : Trade) (e : Event) : Realization :=
  let profit := max 0 ((e.hypotheticalReceiptsCents:Int)-e.hypotheticalCoverCostCents)
  let capital := e.deliveredCapitalIfClosed
  ⟨e.day,⟨profit,capital,ordinaryTerm t.contract e.heldFromIfClosed e.day,none,none⟩,
    false,some (interim e.assessment)⟩

theorem as_if_closed (t : Trade) (e : Event) : forced t e = taxableWorthlessness t e := by
  simp only [forced,taxableWorthlessness,CheckFederalShortWorthlessness.no_deemed_loss,
    CheckFederalShortWorthlessness.earlier_deadline]

def deemed (t : Trade) :=
  t.worthlessnessWhileOpen.filter (fun w =>
    w.day.stamp ≤ t.year.last.stamp && w.before (t.actual.map Settlement.day))

def changedEconomics (t : Trade) (w : Event) :=
  t.actual.any (fun z => t.year.includes z.day &&
    (closing t.seller t.contract z).any (fun c => c.gainCents != (gain w : Int)))

def laterAmounts := "Reconcile deemed gain with a different gain or loss on later actual delivery"

-- Section 1233(h) fixes the date of gain recognition. Actual
-- delivery still controls intervening dispositions under (b)(2).
def afterWorthlessness (t : Trade) : Outcome Result :=
  match t.actual with
  | none => pending t
  | some z =>
    if z.day.stamp < t.year.first.stamp then .outside
    else match closing t.seller t.contract z with
      | none => .needs check
      | some c =>
        match inventory t.seller z.day c.capital false with
        | none => .needs identity
        | some i => .special (report t ⟨z.day,c,false,none⟩ i none)

noncomputable def deliveryPeriods (t : Trade) : Outcome Result :=
  match t.actual with
  | none => intervening t
  | some z =>
    if t.year.first.stamp ≤ z.day.stamp then
      match closing t.seller t.contract z with
      | none => .needs check
      | some c =>
        match periodsDue t.seller z.day c.capital false with
        | none => .needs identity
        | some i => .special (report t ⟨z.day,c,false,none⟩ i none)
    else .outside

theorem actual_cover_controls_periods (t : Trade) : afterWorthlessness t = deliveryPeriods t := by
  simp only [afterWorthlessness,deliveryPeriods,waiting,period_rules]
  cases t.actual with
  | none => rfl
  | some z => by_cases h : z.day.stamp < t.year.first.stamp <;> simp [h] <;> omega

-- Keep the recognized character and assessment period. Holding
-- resets reported alongside them come from the actual trade.
def separateEvents (income actual : Outcome Result) : Outcome Result :=
  match income with
  | .ordinary (.report g) =>
    let current := {g with periodStartsThisYear := []}
    match actual with
    | .ordinary (.pending [] []) => .ordinary (.report current)
    | .ordinary (.pending a b) => .special (.recognizedWhileOpen current a b)
    | .special (.report d) => .special (.recognizedBeforeCover current d)
    | .needs r => .needs r
    | _ => .needs check
  | _ => income

def recognize (t : Trade) : Outcome Result :=
  match deemed t with
  | some w =>
    if !direct t.contract then .needs extension
    else if changedEconomics t w then .needs laterAmounts
    else if !t.year.includes w.day then afterWorthlessness t
    else separateEvents (settle t (forced t w)) (afterWorthlessness t)
  | none =>
    match t.actual with
    | none => pending t
    | some z => execute t z

def recognition (t : Trade) (y : Outcome Result) : Prop :=
  match deemed t with
  | none => (t.actual = none ∧ y = intervening t) ∨
      ∃ z, t.actual = some z ∧ deliveryDue t z y
  | some w =>
    (t.contract ≠ .shortSale ∧ y = .needs extension) ∨
    (t.contract = .shortSale ∧
      (if changedEconomics t w then y = .needs laterAmounts else
        ((t.year.includes w.day = false ∧ y = deliveryPeriods t) ∨
         (t.year.includes w.day ∧ ∃ g, settlementDue t (taxableWorthlessness t w) g ∧
           y = separateEvents g (deliveryPeriods t)))))

theorem first_event (t : Trade) (y : Outcome Result) : recognize t = y ↔ recognition t y := by
  have short : direct t.contract = true ↔ t.contract = .shortSale := by
    cases t.contract <;> simp [direct]
  simp only [recognize,recognition,← cover_or_premium,← year_of_cover,as_if_closed,waiting,
    actual_cover_controls_periods,exists_eq_left']
  cases deemed t <;> cases t.actual <;> simp <;> grind

def mapArbitrage : Outcome CheckFederalShortArbitrage.Additional → Outcome Result
  | .outside => .outside
  | .needs why => .needs why
  | .ordinary x | .special x => .special (.deemedShort x)

inductive Facts where
  | short (t : Trade)
  | arbitrageDisposal (event : CheckFederalShortArbitrage.Change)
  deriving Repr, ToJson, FromJson

def run : Facts → Outcome Result
  | .short t =>
    if t.seller.hedge then .outside else if !recorded t then .needs check
    else if t.seller.opened.stamp > t.year.last.stamp then .outside else recognize t
  | .arbitrageDisposal e => mapArbitrage (CheckFederalShortArbitrage.run e)

def law : Facts → Outcome Result → Prop
  | .short t,y =>
    (t.seller.hedge ∧ y = .outside) ∨ (t.seller.hedge = false ∧
      ((¬recorded t ∧ y = .needs check) ∨ (recorded t ∧
        ((t.year.last.stamp < t.seller.opened.stamp ∧ y = .outside) ∨
         (t.seller.opened.stamp ≤ t.year.last.stamp ∧ recognition t y)))))
  | .arbitrageDisposal e,y => ∃ g, CheckFederalShortArbitrage.law e g ∧ mapArbitrage g = y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ law x y := by
  cases x with
  | short s => simp only [run,law,← first_event]; grind
  | arbitrageDisposal a => simp only [run,law,← CheckFederalShortArbitrage.arbitrage_disposal,exists_eq_left']

def shares (id n : Nat) (day : Date) : Lot :=
  ⟨id,n,day,day,none,false,.share,true,false,.sameProperty,none⟩

def sale : Trade :=
  let closed : Date := ⟨2025,2,3⟩
  let holdings := [{shares 3 100 closed with disposed := some closed},
    {shares 1 25 ⟨2021,1,8⟩ with spouse := true},shares 2 30 ⟨2024,5,7⟩]
  ⟨calendar,⟨⟨2024,7,5⟩,.share,100,.married,false,false,false,none,holdings⟩,
    .shortSale,some ⟨closed,.delivered 3 700000 900000,none⟩,none⟩

theorem spousal_loss_cap :
    run (.short sale) = .ordinary (.report ⟨⟨2025,2,3⟩,some ⟨100,0,-15000000,-5000000,25⟩,
      0,[⟨2,30,⟨2025,2,3⟩⟩,⟨3,70,⟨2025,2,3⟩⟩],none⟩) ∧
    run (.short {sale with seller := {sale.seller with taxpayer := .separatedByDecree}}) =
      .ordinary (.report ⟨⟨2025,2,3⟩,some ⟨100,0,-20000000,0,0⟩,
        0,[⟨2,30,⟨2025,2,3⟩⟩,⟨3,70,⟨2025,2,3⟩⟩],none⟩) := by decide +kernel


theorem separate_disposition_and_deferred_gain :
    let held := {shares 7 4 ⟨2024,2,1⟩ with disposed := some ⟨2025,1,4⟩}
    let t := {sale with seller := {sale.seller with units := 6, holdings := [held]}, actual := none}
    run (.short t) = .ordinary (.pending [⟨7,4,⟨2025,1,4⟩⟩] []) ∧
    run (.short {t with seller := {t.seller with position1092b := true}}) = .ordinary (.pending [] []) :=
  by decide +kernel

def dealer (day : Nat) : Trade :=
  let opening : Date := ⟨2025,5,1⟩
  let cover : Date := ⟨2025,5,day⟩
  let other := shares 5 8 ⟨2025,1,15⟩
  let sold := {shares 6 10 cover with capital := false, disposed := some cover}
  ⟨calendar,⟨opening,.convertibleDebt,10,.entity,true,false,false,none,[other,sold]⟩,
    .shortSale,some ⟨cover,.delivered 6 800 700,none⟩,none⟩

theorem dealer_twenty_days :
    run (.short (dealer 21)) = .ordinary (.report ⟨⟨2025,5,21⟩,some ⟨10,1000,0,0,0⟩,0,[],none⟩) ∧
    run (.short (dealer 22)) = .ordinary (.report ⟨⟨2025,5,22⟩,some ⟨10,1000,0,0,0⟩,0,
      [⟨5,8,⟨2025,5,22⟩⟩],none⟩) := by decide +kernel

def protectedPut : Trade :=
  let start : Date := ⟨2025,1,3⟩
  let scope := {sale.seller with opened := start, holdings := [shares 4 100 start,shares 5 100 ⟨2010,1,1⟩]}
  ⟨calendar,scope,.fixedPut 5000 (.inBooks 4 ⟨2025,1,18⟩),some ⟨⟨2025,11,1⟩,.putExpired true,none⟩,none⟩

theorem puts_are_different_on_loss :
    run (.short protectedPut) = .special (.addPutPremium 4 5000) ∧
    run (.short {protectedPut with contract := .fixedPut 5000 (.inBooks 4 ⟨2025,1,19⟩)}) =
      .ordinary (.report ⟨⟨2025,11,1⟩,some ⟨100,0,-500000,0,0⟩,0,[⟨4,100,⟨2025,11,1⟩⟩],none⟩) :=
  by decide +kernel

def grain : Scope :=
  let opened : Date := ⟨2025,1,12⟩
  let closed : Date := ⟨2025,4,9⟩
  let other := {shares 1 65 opened with disposed := some closed, instrument := .commodity "other" 2025 6 true}
  let later := {shares 2 71 opened with instrument := .commodity "first" 2025 7 true,link := .differentProperty none}
  let young := {shares 3 44 ⟨2024,12,11⟩ with instrument := .commodity "first" 2025 6 true}
  {sale.seller with opened,property := young.instrument,holdings := [other,later,young]}

theorem same_month_different_market :
    inventory grain ⟨2025,4,9⟩ true false = some ⟨65,35,0,[⟨3,35,⟨2025,4,9⟩⟩]⟩ ∧
    run (.short {sale with seller := {grain with businessHedgeCommodity := true}}) = .outside :=
  by decide +kernel

-- Conversion contracts held at the opening-day close have priority
-- even when the underlying instrument is not itself identical.
def arbitrage : Scope :=
  let day : Date := ⟨2025,6,1⟩
  let label := some (Arbitrage.mk true true day day)
  let rights := {shares 2 100 day with
    disposed := some ⟨2025,9,1⟩,
    instrument := .stockInterestOrRight,link := .differentProperty (some false),arbitrage := label}
  {sale.seller with opened := day,arbitrage := label,holdings := [shares 1 100 ⟨2025,3,1⟩,rights]}

theorem disposal_of_arbitrage_coverage :
    inventory arbitrage ⟨2025,10,9⟩ true false = some ⟨0,100,0,[⟨2,100,⟨2025,9,1⟩⟩]⟩ ∧
    run (.arbitrageDisposal ⟨calendar,arbitrage,⟨2025,9,1⟩,some ⟨2025,10,9⟩⟩) =
      .special (.deemedShort ⟨⟨2025,9,1⟩,100,[⟨1,100,⟨2025,10,9⟩⟩]⟩) := by decide +kernel

def collapsed : Trade :=
  let day : Date := ⟨2025,12,30⟩
  {sale with
    seller := {sale.seller with holdings := []},actual := none,
    worthlessnessWhileOpen := some ⟨day,true,150000,0,true,day,⟨none,some ⟨2026,4,15⟩,⟨2026,5,1⟩⟩⟩}

theorem worthless_open_short :
    run (.short collapsed) = .ordinary (.report ⟨⟨2025,12,30⟩,some ⟨100,0,15000000,0,0⟩,
      0,[],some ⟨some ⟨2032,4,15⟩,true⟩⟩) ∧
    run (.short {collapsed with contract := .futureToSell1234B}) = .needs extension := by decide +kernel

def lostValue (priorYear : Bool) : Trade :=
  let day : Date := if priorYear then ⟨2024,11,1⟩ else ⟨2025,1,1⟩
  let lot := {shares 9 70 ⟨2025,4,1⟩ with disposed := some ⟨2025,7,2⟩}
  {collapsed with
    seller := {collapsed.seller with holdings := [lot]}
    worthlessnessWhileOpen := collapsed.worthlessnessWhileOpen.map
      (fun w => {w with day,heldFromIfClosed := day})}

theorem recognized_does_not_release_the_short :
    run (.short (lostValue true)) = .ordinary (.pending [⟨9,70,⟨2025,7,2⟩⟩] []) ∧
    run (.short (lostValue false)) =
      .special (.recognizedWhileOpen ⟨⟨2025,1,1⟩,some ⟨100,0,15000000,0,0⟩,
        0,[],some ⟨some ⟨2032,4,15⟩,true⟩⟩ [⟨9,70,⟨2025,7,2⟩⟩] []) := by decide +kernel

theorem ambiguous_delivered_covers :
    CheckFederalShortCharacter.overlap 50 20 16 none = none ∧
    CheckFederalShortCharacter.overlap 50 50 16 none = some 16 := by decide +kernel

-- For a delivered stock/security short use §1091's own timing
-- rule. The per-unit money scale is the number of covered units.
def toWashSale (x : Trade) (id issue : Nat) (commitmentToAcquireDelivered : Option Date)
    (ordinaryCourse : Bool) : Option CheckFederalWashEvents.Sale := do
  guard (recorded x && direct x.contract && !x.seller.property.commodityFuture &&
    x.seller.property != .other && (deemed x).isNone)
  let z ← x.actual
  let .delivered lot p b := z.event | none
  let cover ← findLot x.seller lot
  guard (b > p && commitmentToAcquireDelivered.all (fun d => d.valid && d.stamp ≤ cover.acquired.stamp))
  let owned := cover.acquired.stamp ≤ x.seller.opened.stamp ||
    commitmentToAcquireDelivered.any (fun d => d.stamp ≤ x.seller.opened.stamp)
  let side := CheckFederalWashEvents.Side.shortOrFuturesToSell x.seller.opened owned true
  return ⟨id,issue,cover.acquired,z.day,none,side,x.seller.dealer1236,ordinaryCourse,b,p,x.seller.units⟩

theorem wash_sale_window_can_precede_recognition :
    (toWashSale sale 1 1 none false).map CheckFederalWashEvents.referenceDate = some ⟨2025,2,3⟩ ∧
    (toWashSale sale 1 1 (some ⟨2024,7,2⟩) false).map CheckFederalWashEvents.referenceDate =
      some ⟨2024,7,5⟩ := by decide +kernel

def returns := rule law run agrees (.short sale)

def previouslyRecognized : Trade :=
  let t := lostValue true
  let d : Date := ⟨2025,12,1⟩
  let delivered := {shares 12 100 d with disposed := some d}
  {t with seller := {t.seller with holdings := t.seller.holdings ++ [delivered]}
          actual := some ⟨d,.delivered 12 150000 0,none⟩}

theorem close_without_duplicate_gain :
    run (.short previouslyRecognized) =
      .special (.report ⟨⟨2025,12,1⟩,none,0,[⟨9,70,⟨2025,7,2⟩⟩,⟨12,30,⟨2025,12,1⟩⟩],none⟩) := by
  decide +kernel

end TaxLaw.CheckFederalShortSales
