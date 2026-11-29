import TaxLaw.CompanyChecks
import TaxLaw.CarryPeriods

/-! One 2024 vintage in an ordinary domestic C corporation. Capital
    gains have NOT already been included in operating profit. The book
    bases and Schedule P adjustments must reflect these distinct offsets. -/
namespace TaxLaw.CompanyHistory
open Lean Periods

structure Ledger where
  newNetCapitalLoss2024 : Nat
  taking : List Taken
  capitalGainNet2025 : Nat
  minimumImposed2024 : Nat
  unusedCredit2024 : Nat
  deriving Repr, ToJson, FromJson

structure Return where
  beforeCapital : Corp.Corporation2025
  federal : Ledger
  california : Ledger
  federalCapacities2021to2023 : Window Receives
  verifiedSameCCompanyAndNoGroupReturn : Bool
  verifiedBookAndAMTAdjustmentsAndNoDuplicateEntries : Bool
  ownershipOrOtherLimitUnresolved : Bool
  deriving Repr, ToJson, FromJson

structure CapitalUse where
  loss2024 : Schedule
  year2025 : Next
  included : Nat
  deriving Repr, ToJson, DecidableEq

def useCapital (ca : Bool) (w : Window Receives) (l : Ledger) : CapitalUse :=
  let s := scheduled ca w l.newNetCapitalLoss2024 (l.taking.map expropriated).sum
  let n := advance 1 s.forwardShort l.capitalGainNet2025
  ⟨s,n,l.capitalGainNet2025-n.applied.ordinary-n.applied.foreign⟩

theorem gains_reconcile (ca : Bool) (w : Window Receives) (l : Ledger) :
    let z := useCapital ca w l
    z.included + z.year2025.applied.ordinary + z.year2025.applied.foreign = l.capitalGainNet2025 := by
  have h := (forward_priority (scheduled ca w l.newNetCapitalLoss2024
    (l.taking.map expropriated).sum).forwardShort 1 l.capitalGainNet2025).1
  unfold useCapital
  simp only; omega

def available (l : Ledger) := l.minimumImposed2024 + l.unusedCredit2024

def post (x : Return) (us ca : CapitalUse) : Corp.Corporation2025 :=
  let c := x.beforeCapital
  { c with
    federalAdjustment := c.federalAdjustment + us.included,
    stateAdjustmentBeforeSourcing := c.stateAdjustmentBeforeSourcing + ca.included,
    state := {c.state with priorMinimumCredit := available x.california} }

def usedUS (l : Ledger) (u : Corp.FederalTax) :=
  Minimum.credit (available l) (Minimum.headroom .federalCompany u.regular u.foreignCredit u.beat u.tentative)

-- Schedule P (100). A1/A2 and then the prior-year credit precede
-- credits that can take tax below TMT. The minimum franchise floor
-- still applies. The $5m business cap does not cap the prior-year credit.
def usedCA (balance other : Nat) (s : California.Enterprise.CorporateLine) :=
  let cap := (s.regular - max s.tmt s.minimum).toNat
  Minimum.credit balance (cap - min 5000000 other)

theorem credit_already_applied (p : California.Enterprise.Corporation) :
    let line := California.Enterprise.corporate p
    let k := usedCA p.priorAMT p.businessAboveTMT line
    k.allowed ≤ line.credits.toNat := by
  simp only [usedCA,California.Enterprise.corporate,Minimum.credit,California.pos]
  omega

theorem preserved_tentative (l : Ledger) (p : Int) (u : Corp.Federal) :
    let t := Corp.federal p u
    t.tentative ≤ t.netTax - (usedUS l t).allowed := by
  simp only [usedUS,Minimum.credit,Minimum.headroom,reduceIte,Corp.federal,Corp.additional]
  omega

structure Result where
  federalCapital : CapitalUse
  californiaCapital : CapitalUse
  federalCredit : Minimum.Credit
  californiaCredit : Minimum.Credit
  taxes : Corp.Both
  deriving Repr, ToJson

def finish (x : Return) (u c : CapitalUse) (base : Corp.Both) : Result :=
  let k := usedUS x.federal base.federal
  let q := usedCA (available x.california) x.beforeCapital.state.businessAboveTMT base.california
  let us := {base.federal with netTax := base.federal.netTax - k.allowed}
  ⟨u,c,k,q,{base with federal := us, netTax := base.california.tax + us.netTax}⟩

theorem state_not_taken_twice (x : Return) (u c : CapitalUse) (base : Corp.Both) :
    let t := finish x u c base
    t.taxes.california = base.california ∧
      t.taxes.netTax = base.california.tax + t.taxes.federal.netTax := ⟨rfl,rfl⟩

def calculate (x : Return) : Except String Result := do
  let c := x.beforeCapital
  let w := x.federalCapacities2021to2023
  unless x.verifiedSameCCompanyAndNoGroupReturn && x.verifiedBookAndAMTAdjustmentsAndNoDuplicateEntries
      && !x.ownershipOrOtherLimitUnresolved do
    throw "Review vintages, IRC 382-384, book/AMT bases or duplicate carry amounts"
  let .allHere := c.state.apportionment
    | throw "History requires all California business income"
  if c.us.retained.isSome || c.nonbusinessHere != 0 || c.nonbusinessElsewhere != 0 ||
      c.state.solicitation.isSome || c.state.priorMinimumCredit != 0 ||
      c.state.activities.daysInYear != 365 || c.us.group.start > 2021 then
    throw "Review history, other liabilities, apportionment, or duplicate credit"
  if available x.federal > 0 && Corp.beatSubject (Corp.largeReceipts c.us.group) c.us.erosion then
    throw "Review BEAT recomputation with federal credit"
  let u := useCapital false w x.federal
  let s := useCapital true w x.california
  let tax ← Corp.calculate (post x u s)
  return finish x u s tax

def lossExample (capacity : Nat) : Return :=
  let z : Receives := ⟨.ordinary,0,0⟩
  let l : Ledger := ⟨90000,[],60000,0,0⟩
  ⟨Cases.company,l,{l with minimumImposed2024 := 1500},
   ⟨⟨.ordinary,capacity,50000⟩,z,z⟩,true,true,false⟩

def camtExample : Return :=
  let c := Cases.largeCo
  let e := {c.us.erosion with benefits := 0}
  let u := {c.us with adjustedFinancialIncome := 200000000, erosion := e}
  let l : Ledger := ⟨0,[],0,14000000,1000000⟩
  let zero : Ledger := ⟨0,[],0,0,0⟩
  {lossExample 0 with beforeCapital := {c with us := u}, federal := l, california := zero}

def contractExample : PersonLoss :=
  -- $20,001 net contract loss, combined with other capital transactions.
  -- $7,001 of earlier capacity leaves a deliberate nonintegral term split.
  ⟨.single,⟨-10000,-12000⟩,84000,0,false,true,-20001,
    ⟨⟨9000,8000,4000⟩,⟨3001,5000,4000⟩,⟨0,9000,4000⟩⟩⟩

structure Election where
  federal : PersonLoss
  california : History.StateD
  verifiedContractStatusAndCarrybackBases : Bool
  deriving Repr, ToJson, FromJson

structure Contrast where
  federal : PersonEffect
  caBack : Nat
  caCarry : Nat
  deriving Repr, ToJson, DecidableEq

def compare (x : Election) : Except String Contrast := do
  if !x.verifiedContractStatusAndCarrybackBases || x.federal.estateOrTrust then
    throw "Only verified individual §1256 gains, loss and NOL capacities"
  return ⟨person false x.federal, (person true x.federal).backDollars.sum,
          History.stateLoss x.federal.filing x.california⟩

def contracts (vote : Bool) : Election :=
  ⟨{contractExample with elected := vote},⟨-22000,90000⟩,true⟩

theorem election_changes_character :
    ((compare (contracts true)).toOption.map fun a =>
      (a.federal.backDollars.sum, a.federal.nextFifths.short, a.federal.nextFifths.long, a.caBack, a.caCarry)) =
      some (7001,20998,38997,0,19000) ∧
    ((compare (contracts false)).toOption.map fun a => (a.federal.backDollars.sum,a.caCarry)) =
      some (0,19000) := by decide +kernel

theorem company_years :
    ((calculate (lossExample 50000)).toOption.map fun r =>
      (r.federalCapital.included, r.californiaCapital.included, r.taxes.netTax)) = some (20000,0,30999) ∧
    ((calculate (lossExample 0)).toOption.map (·.taxes.netTax)) = some 26799 ∧
    ((calculate camtExample).toOption.map fun r =>
      (r.federalCredit.allowed,r.federalCredit.remaining,r.taxes.federal.netTax)) =
      some (12000000,3000000,30000000) := by decide +kernel

end TaxLaw.CompanyHistory
