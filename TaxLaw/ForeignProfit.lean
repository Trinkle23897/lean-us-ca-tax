import TaxLaw.InsuredForeign
namespace TaxLaw.Overseas
open Lean SourceReading Markets

structure ForeignEP where
  earnings : Nat
  distributionBarredByForeignLaw : Nat
  secretarySatisfied : Bool
  deriving Repr, ToJson, FromJson
def distributable (q : ForeignEP) :=
  if q.secretarySatisfied then q.earnings-q.distributionBarredByForeignLaw else q.earnings
def restrictedEP : Article "US:964" :=
  ⟨checked (fun _ => true) ForeignEP.secretarySatisfied ForeignEP.earnings
    (fun q => q.earnings-q.distributionBarredByForeignLaw) distributable (fun _ _ => rfl)⟩

structure Subpart where
  items : List BaseGroup
  netBoycottIllegalPaymentsAndSanctioned : Nat
  ep : ForeignEP
  priorEPReductionsPending : Nat
  deriving Repr, ToJson, FromJson
def exceptionECI (usSource effective treatyFreeOrReduced : Bool) :=
  usSource && effective && !treatyFreeOrReduced
/-- Remove §952(b) income and related deductions first. Single basket,
    no related deficit sharing, activity deficit, carry chain or deficit EP. -/
structure InclusionAccount where
  eligible : Nat
  current : Nat
  restored : Nat
  pending : Nat
  deriving DecidableEq, Repr, ToJson
def subpartAccount (s : Subpart) : InclusionAccount :=
  let e := distributable s.ep
  let v := netBase s.items+s.netBoycottIllegalPaymentsAndSanctioned
  let r := min (e-v) s.priorEPReductionsPending
  ⟨v,min v e,r,s.priorEPReductionsPending-r+(v-e)⟩
def ceiling : Article "US:952" :=
  ⟨direct (fun s : Subpart => s.items.all (fun p => p.gross ≥ p.allocableDeductions))
    subpartAccount⟩
theorem recapture_book (s : Subpart) :
    let a := subpartAccount s
    a.current + a.restored ≤ distributable s.ep ∧
    a.current + a.restored + a.pending = a.eligible + s.priorEPReductionsPending := by
  simp only [subpartAccount]; omega
theorem us_treaty_exception :
    exceptionECI true true false ∧ !exceptionECI true true true := by decide +kernel

-- A calendar 2025 CFC, one class, common dates of purchase. §70354(c)
-- and Treas. Reg. 1.951-1(b): share one dividend pool between both kinds.
structure ReceivedByOther where
  date : California.Date
  amount : Nat
  taxableIncreaseDocumented : Nat
  deriving Repr, ToJson, FromJson
def reductionAllowed (ownedByJune28 : Bool) (d : ReceivedByOther) :=
  if ownedByJune28 && d.date.stamp ≤ 20250628 then d.amount
  else min d.taxableIncreaseDocumented d.amount
structure OwnedCFC where
  daysControlled : Nat
  usPerson : Bool
  includingAttributed : Equity
  actualOnLastCFCDay : Fraction
  daysNotOwned : Nat
  heldByJune28 : Bool
  dividendsToOthers : List ReceivedByOther
  deriving Repr, ToJson, FromJson
def correctOwner (v : OwnedCFC) :=
  v.daysControlled ≤ 365 && v.daysNotOwned ≤ 365 &&
   v.actualOnLastCFCDay.valid && shareOK v.includingAttributed &&
   (v.actualOnLastCFCDay.owned == 0 || v.daysNotOwned < 365) &&
   v.dividendsToOthers.all (fun p => p.date.valid && p.date.year == 2025 &&
                                        p.taxableIncreaseDocumented ≤ p.amount)
def subjectOwner (v : OwnedCFC) :=
  v.usPerson && ownsTenth v.includingAttributed && v.daysControlled > 0 &&
      v.actualOnLastCFCDay.owned > 0
def dividendsAllowed (v : OwnedCFC) :=
  (v.dividendsToOthers.map (reductionAllowed v.heldByJune28)).sum
def assigned (v : OwnedCFC) (amount other : Nat) :=
  let n := v.actualOnLastCFCDay.owned
  let d := v.actualOnLastCFCDay.total*365
  let p := amount + other
  let before := n*v.daysControlled*p
  let removed := min (d*dividendsAllowed v) (p*n*v.daysNotOwned)
  if subjectOwner v then DRD.ratio (before-removed) (p*d) amount else 0
def shareholder2025 : Article "US:951" :=
  ⟨direct (fun q : OwnedCFC × Nat × Nat => correctOwner q.1)
    (fun (p,f,t) => (assigned p f t,assigned p t f))⟩
theorem attribution_alone (p : OwnedCFC) (f t : Nat) (h : p.actualOnLastCFCDay.owned = 0) :
    assigned p f t = 0 := by simp [assigned,subjectOwner,h]
theorem transition_days :
    reductionAllowed true ⟨⟨2025,6,28⟩,110,20⟩ = 110 ∧
    reductionAllowed true ⟨⟨2025,6,29⟩,110,20⟩ = 20 ∧
    reductionAllowed false ⟨⟨2025,6,28⟩,110,20⟩ = 20 := by decide +kernel
end TaxLaw.Overseas
