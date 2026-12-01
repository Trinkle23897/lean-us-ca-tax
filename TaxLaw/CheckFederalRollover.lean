import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalStockExclusion
import TaxLaw.CheckFederalPartnerRollover
import TaxLaw.CheckFederalReplacements

namespace TaxLaw.CheckFederalRollover
open Lean StatutoryCheck

open California (Date)
open CheckFederalIssuer (test)
open CheckFederalStockExclusion (Holder corporate)
open CheckFederalShareHistory (earliest path issueDay testThrough)
open CheckFederalStartupGains (Lot realized lotOK founder)
open CheckFederalReplacements (Cost Entry Purchase)
open CheckFederalPartnerRollover (Capital Interest)

-- Includes a valid election made by the entity for the owner.
-- The extension dates include relief under §§7503, 7508 and 7508A.
inductive Election where
  | none | consentToRevoke | permissionForLateElection
  | byDueDate (elected filingDeadline : Date)
  | automaticRelief (timelyOriginal requiredNotation : Bool)
      (elected unextendedDeadline : Date) (adjustedReliefDeadline : Option Date)
  deriving Repr, ToJson, FromJson

def elected : Election → Option Bool
  | .none | .consentToRevoke => some false
  | .permissionForLateElection => some true
  | .byDueDate d t => if d.valid && t.valid then some (d.stamp ≤ t.stamp) else none
  | .automaticRelief filed noted d due adjusted =>
    if !filed || !noted then some false else
    let last := adjusted.getD (Procedure.months due 6)
    if d.valid && due.valid && last.valid then some (d.stamp ≤ last.stamp) else none

structure Facts where
  taxpayer : Holder
  sale : Lot
  election : Election
  ordinaryGainCents : Nat
  partner : Option (Capital × Interest)
  replacementDeadlineByRelief : Option Date
  purchases : List Purchase
  deriving Repr, ToJson, FromJson

def wellFormed (x : Facts) :=
  x.taxpayer.taxYear.any (fun p => lotOK p.1 p.2 x.sale) &&
  x.sale.deferredElsewhereCents == 0 && x.ordinaryGainCents ≤ realized x.sale &&
  x.replacementDeadlineByRelief.all (fun d => d.valid && x.sale.sold.stamp ≤ d.stamp) &&
  (x.purchases.map Purchase.id).eraseDups.length == x.purchases.length

-- Ignore §1223 rollover tacking. Conversions, gifts and qualifying
-- distributions preserve continuity under §1202(f),(h) directly.
def longEnough (t : Lot) := decide ((Procedure.months (issueDay t.stock) 6).stamp < t.sold.stamp)
def candidate (x : Facts) :=
  longEnough x.sale && path x.sale.stock && realized x.sale > x.ordinaryGainCents

def offset (t : Lot) : Option Bool :=
  match earliest t.stock.positions with
  | none => some true
  | some h =>
    let day := issueDay t.stock
    if !h.electionToRecognizeFirstDayFMV || h.day.stamp ≤ (Procedure.months day 6).stamp then some false
    else if h.day.stamp > day.stamp+50000 then some true else none

structure Bill where
  realizedCents : Nat
  recognizedBefore1202Cents : Nat
  ordinaryCents : Nat
  deferredCents : Nat
  newlyAvailableCostCents : Nat
  replacementBases : List Entry
  form8949ColumnGForR : Int
  deriving Repr, DecidableEq, ToJson

def accounting (x : Facts) (cap : Nat) (cs : List Cost) : Bill :=
  let gross := x.sale.proceedsCents
  let n := realized x.sale
  let cost := (cs.map Cost.unusedCents).sum
  let deferred := min cap (min (n-x.ordinaryGainCents) (n-(gross-cost)))
  ⟨n,n-deferred,x.ordinaryGainCents,deferred,cost,
    CheckFederalReplacements.reduce deferred cs,-(deferred : Int)⟩

def recognition (x : Facts) (cap : Nat) (cs : List Cost) : Bill :=
  let n := realized x.sale
  let cost := (cs.map Cost.unusedCents).sum
  let floor := max x.ordinaryGainCents (x.sale.proceedsCents-cost)
  let keep := min n (max floor (n-cap))
  let deferred := n-keep
  ⟨n,keep,x.ordinaryGainCents,deferred,cost,CheckFederalReplacements.offsets deferred 0 cs,
    (keep : Int)-(n : Int)⟩

theorem gain_and_basis (x : Facts) (e : Nat) (cs : List Cost) :
    accounting x e cs = recognition x e cs := by
  have order (n : Nat) : CheckFederalReplacements.reduce n cs = CheckFederalReplacements.offsets n 0 cs :=
    CheckFederalReplacements.basis_by_purchase cs n 0
  simp only [accounting,recognition,order,Bill.mk.injEq]
  grind

def missing := "Supply the elected sale, dates, ordinary gain and unique purchase identifiers"
def issuer := "Complete the sold stock issuance and activity record"
def shortRule := "Resolve the analogous section 1202(j) holding test for this elected offsetting short position"
def replacements := "Supply cost and redemption records, and activity through the first six months of holding"
def shares := "Supply the section 1.1045-1 capital history and sale or distribution shares"

def amount (x : Facts) : Outcome Bill :=
  match CheckFederalReplacements.record x.sale.sold x.replacementDeadlineByRelief x.purchases with
  | none => .needs replacements
  | some cs =>
    if (cs.map Cost.unusedCents).sum ≤ x.sale.proceedsCents-realized x.sale then
      .ordinary (accounting x 0 cs)
    else match CheckFederalPartnerRollover.ceiling x.sale x.partner with
      | none => .needs shares
      | some cap => .ordinary (accounting x cap cs)

def amountsDue (x : Facts) (y : Outcome Bill) : Prop :=
  let record := CheckFederalReplacements.byDate x.sale.sold x.replacementDeadlineByRelief x.purchases
  (record = none ∧ y = .needs replacements) ∨ ∃ cs, record = some cs ∧
    let price := (cs.map Cost.unusedCents).sum
    let cap := CheckFederalPartnerRollover.maximum x.sale x.partner
    ((price ≤ x.sale.proceedsCents-realized x.sale ∧ y = .ordinary (recognition x 0 cs)) ∨
     (x.sale.proceedsCents-realized x.sale < price ∧
       ((cap = none ∧ y = .needs shares) ∨ ∃ e, cap = some e ∧ y = .ordinary (recognition x e cs))))

theorem amount_due (x : Facts) (y : Outcome Bill) : amount x = y ↔ amountsDue x y := by
  simp only [amount,amountsDue,← CheckFederalReplacements.earliest_first,
    ← CheckFederalPartnerRollover.partner_limit,← gain_and_basis]
  cases CheckFederalReplacements.record x.sale.sold x.replacementDeadlineByRelief x.purchases <;> simp [eq_comm]
  cases CheckFederalPartnerRollover.ceiling x.sale x.partner <;> simp <;> grind

def eligibility (x : Facts) :=
  test x.sale.stock.issued (testThrough x.sale.stock x.sale.sold)

def run (x : Facts) : Outcome Bill :=
  if corporate x.taxpayer || elected x.election == some false then .outside
  else if !wellFormed x then .needs missing
  else if !candidate x || offset x.sale == some false || eligibility x == some false then .outside
  else if (elected x.election).isNone then .needs missing
  else if (eligibility x).isNone then .needs issuer
  else if (offset x.sale).isNone then .needs shortRule
  else amount x

def maySell (x : Facts) : Prop :=
  x.sale.sold.stamp > (Procedure.months (issueDay x.sale.stock) 6).stamp ∧
    realized x.sale > x.ordinaryGainCents ∧ CheckFederalShareHistory.entitled x.sale.stock

def law (x : Facts) (y : Outcome Bill) : Prop :=
  let e := elected x.election
  let s := CheckFederalIssuer.eligibility x.sale.stock.issued (testThrough x.sale.stock x.sale.sold)
  let h := offset x.sale
  ((x.taxpayer = .corporation ∨ e = some false) ∧ y = .outside) ∨
  (x.taxpayer ≠ .corporation ∧ e ≠ some false ∧
    ((wellFormed x = false ∧ y = .needs missing) ∨
     (wellFormed x = true ∧
       ((¬maySell x ∨ h = some false ∨ s = some false) ∧ y = .outside ∨
        (maySell x ∧ h ≠ some false ∧ s ≠ some false ∧
          ((e = none ∧ y = .needs missing) ∨
           (e = some true ∧ s = none ∧ y = .needs issuer) ∨
           (e = some true ∧ s = some true ∧ h = none ∧ y = .needs shortRule) ∨
           (e = some true ∧ s = some true ∧ h = some true ∧ amountsDue x y)))))))

theorem agrees (x : Facts) (y : Outcome Bill) : run x = y ↔ law x y := by
  have corp : corporate x.taxpayer = true ↔ x.taxpayer = .corporation := by cases x.taxpayer <;> simp [corporate]
  have can : candidate x = true ↔ maySell x := by
    simp [candidate,maySell,longEnough,CheckFederalShareHistory.path_exact,and_assoc,and_left_comm,and_comm]
  have opt (p : Option Bool) : p = none ∨ p = some true ∨ p = some false := by
    cases p <;> simp
  simp only [run,law,← amount_due,← CheckFederalIssuer.qualification,← can,← corp,
    show test x.sale.stock.issued (testThrough x.sale.stock x.sale.sold) = eligibility x from rfl]
  have := opt (elected x.election)
  have := opt (offset x.sale)
  have := opt (eligibility x)
  grind (splits := 20)

-- Feed just the deferred amount into the issuer's annual §1202
-- computation. Other lots must be for this taxpayer and issuer.
def excludeBalance (x : Facts) (others : List Lot) (priorHalfCents : Nat)
    (allocation : Option CheckFederalStartupGains.Rates) : Outcome CheckFederalStockExclusion.Result :=
  let file := fun d => CheckFederalStockExclusion.run (.sale
    ⟨x.taxpayer,{x.sale with deferredElsewhereCents := d} :: others,priorHalfCents,allocation⟩)
  match run x with
  | .needs reason => .needs reason
  | .outside => file x.sale.deferredElsewhereCents
  | .ordinary b | .special b => file b.deferredCents

def bought (id day cost : Nat) : Purchase :=
  let issue := CheckFederalIssuer.founderIssue
  let firm := {issue.corporation with
    date := ⟨2025,12,day⟩,
    immediatelyAfter := [⟨[],cost,200000000,0,0⟩]}
  let history := issue.periods.map (fun p => {p with through := ⟨2026,6,30⟩})
  ⟨id,{issue with corporation := firm,periods := history},.cost1012,cost,0,0,none⟩

def investor : Facts :=
  ⟨.individual CheckFederalSenior.couple,founder,.byDueDate ⟨2026,4,12⟩ ⟨2026,4,15⟩,
    0,none,none,[bought 1 30 250000000,bought 2 9 760000000,bought 3 31 9000000]⟩

theorem rollover_then_exclusion :
    run investor = .ordinary ⟨1260000000,260000000,0,1000000000,1010000000,
      [⟨2,20271209,760000000,0⟩,⟨1,20271230,240000000,10000000⟩],-1000000000⟩ ∧
    excludeBalance investor [] 120000000 none = .ordinary (.exclusion
      ⟨1880000000,⟨0,0,0,520000000⟩,520000000,52000000000,0,0,0⟩) := by decide +kernel

theorem six_months_ignore_tacking :
    longEnough {founder with
      stock := {founder.stock with issued := (bought 1 9 1).issued, priorStockTackingStart1223 := some ⟨2001,1,1⟩},
      sold := ⟨2026,6,9⟩} = false ∧
    run {investor with election := .none, purchases := []} = .outside := by decide +kernel

def rollover := rule law run agrees investor


-- When preparing a subsequent return, restore the replacement's
-- original investment and show the §1045 reduction separately.
-- A positive reduction establishes §1223(13) tacking. Purchases to
-- which no gain is traced, or several sales financing one replacement,
-- require a separate tracing of each part.
def replacementLot (x : Facts) (id : Nat) (sold : Date) (salePrice : Nat) :
    Option Lot := do
  let .ordinary b := run x | none
  let p ← x.purchases.find? (fun p => p.id == id)
  let entry ← b.replacementBases.find? (fun row => row.id == id)
  let day := CheckFederalReplacements.acquired p
  guard (entry.basisReductionCents > 0 && p.takenOnPriorSalesCents == 0 &&
    sold.valid && day.stamp ≤ sold.stamp && p.disposed.all (· == sold))
  let prior := x.sale.stock
  let gap := civilDay day - civilDay x.sale.sold
  let stock : CheckFederalShareHistory.Stock :=
    ⟨p.issued,[],none,some (CheckFederalShareHistory.exclusionStart prior),[],
      some (CheckFederalShareHistory.lostDays prior + gap)⟩
  return ⟨stock,⟨p.costCents,0,entry.basisReductionCents,[],0,0⟩,sold,salePrice,0,
    .outsideOrDistrictOfColumbia⟩

theorem replacement_tracks_two_periods :
    (replacementLot investor 1 ⟨2025,12,31⟩ 250000000).map (fun p =>
      (CheckFederalShareHistory.trueBasis p.basis,CheckFederalShareHistory.lostDays p.stock,
       CheckFederalStartupGains.mature p.stock p.sold,longEnough p)) =
      some (10000000,59,true,false) ∧
    (replacementLot investor 3 ⟨2025,12,31⟩ 9000000).isNone := by decide +kernel

theorem nonholding_days (prior priorSale bought last missingDays : Nat)
    (a : prior+missingDays ≤ priorSale) (b : priorSale ≤ bought) (c : bought ≤ last) :
    last-prior-(missingDays+(bought-priorSale)) = (priorSale-prior-missingDays)+(last-bought) := by
  omega

end TaxLaw.CheckFederalRollover
