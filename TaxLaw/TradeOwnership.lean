import TaxLaw.TradeRecovery
namespace TaxLaw.TradeParts
open Lean
open Markets

-- The *taxpayer* computes the deduction. Allocate eligible items,
-- not the result of applying an entity-level income limit.
structure Lines where
  qbi : Int
  wage : Nat
  ubia : Nat
  reit : Nat
  ptp : Int
  deriving Repr, FromJson, ToJson, DecidableEq

def portion (f : Fraction) (value : Nat) :=
  min value (Growers.ratio f.owned f.total value)
def signedPortion (f : Fraction) (value : Int) :=
  if value < 0 then -(portion f value.natAbs : Int) else (portion f value.natAbs : Int)

-- A separate row (and hence fraction) per differently allocated
-- item. §1.199A-2(a)(3) uses last-day shares for S corporation UBIA.
inductive Interest where
  | partnership (item wageExpense lastDepreciation : Fraction)
  | sCompany (proRata lastStock : Fraction)
  | estateOrTrust (separateDNI distributedOrRequired : Nat)
  | grantor (belongs : Fraction)
  deriving Repr, FromJson, ToJson

def beneficiary (dni toRecipient : Nat) : Fraction := ⟨toRecipient,max dni 1⟩
def weights : Interest → Fraction × Fraction × Fraction
  | .partnership i w a => (i,w,a)
  | .sCompany i last => (i,i,last)
  | .estateOrTrust n m => let i := beneficiary n m; (i,i,i)
  | .grantor i => (i,i,i)
def valid (o : Interest) :=
  let (i,w,a) := weights o
  i.valid && w.valid && a.valid &&
    match o with | .estateOrTrust d v => decide (v ≤ d) | _ => true

def allocate (o : Interest) (l : Lines) : Lines :=
  let (i,w,a) := weights o
  ⟨signedPortion i l.qbi,portion w l.wage,portion a l.ubia,portion i l.reit,signedPortion i l.ptp⟩

def rest (whole q : Lines) : Lines :=
  ⟨whole.qbi-q.qbi,whole.wage-q.wage,whole.ubia-q.ubia,whole.reit-q.reit,whole.ptp-q.ptp⟩

theorem all_items (o : Interest) (l : Lines) :
    let b := allocate o l
    let t := rest l b
    b.qbi+t.qbi = l.qbi ∧ b.wage+t.wage = l.wage ∧ b.ubia+t.ubia = l.ubia ∧
      b.reit+t.reit = l.reit ∧ b.ptp+t.ptp = l.ptp := by
  simp only [rest,allocate,portion]; omega

theorem pass_ownership (i w a : Fraction) (l : Lines) :
    let p := allocate (.partnership i w a) l
    let s := allocate (.sCompany i a) l
    p.qbi = s.qbi ∧ p.wage = portion w l.wage ∧ s.wage = portion i l.wage ∧
    p.ubia = portion a l.ubia ∧ s.ubia = portion a l.ubia :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem no_distribution (l : Lines) (v : Nat) (ok : valid (.estateOrTrust 0 v)) :
    let b := allocate (.estateOrTrust 0 v) l
    b = ⟨0,0,0,0,0⟩ ∧ rest l b = l := by
  have z : v = 0 := by simp [valid] at ok; grind
  subst v; cases l; simp [allocate,weights,beneficiary,rest,portion,signedPortion,Growers.ratio]

-- Presumption of zero for an unreported POSITIVE item. Corrected
-- reporting and rebuttal must be established separately, at each tier.
structure Report where
  business : Bool
  wages : Bool
  assets : Bool
  deriving Repr, FromJson, ToJson
def k1 (a : Report) (l : Lines) : Lines :=
  { l with qbi := if a.business then l.qbi else min l.qbi 0,
           wage := if a.wages then l.wage else 0,
           ubia := if a.assets then l.ubia else 0 }
def onward (a : Report) (l : Lines) (u : Interest) := allocate u (k1 a l)

theorem missing_through_tiers (q : Lines) (first next : Report) :
    (first.business = false → (k1 next (k1 first q)).qbi = min q.qbi 0) ∧
    (first.wages = false → (k1 next (k1 first q)).wage = 0) ∧
    (first.assets = false → (k1 next (k1 first q)).ubia = 0) := by
  simp [k1]; grind

-- §199A(g)(5)(B). Allocated production amounts enter the
-- cooperative's signed patronage computation.
def cooperativePartner (i w : Fraction) (partnership : Growers.Member) : Growers.Member :=
  ⟨signedPortion i partnership.taxable, signedPortion i partnership.productionNet,
   portion w partnership.qualifiedWages⟩
theorem production_loss (m : Growers.Member) (i w : Fraction) :
    (m.productionNet ≤ 0 → (cooperativePartner i w m).productionNet ≤ 0) ∧
      (cooperativePartner i w m).qualifiedWages ≤ m.qualifiedWages := by
  simp [cooperativePartner,signedPortion,portion]; grind
end TaxLaw.TradeParts
