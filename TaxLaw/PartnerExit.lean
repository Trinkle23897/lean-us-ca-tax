import TaxLaw.PartnerPayout
import TaxLaw.Wealth

namespace TaxLaw.FirmPartner
open Lean SourceReading

structure Hot where
  ordinaryReceivablesAndRecapture : Int
  foreignStock1248 : Nat
  naturalResources1254 : Nat
  inventory : Int
  deriving Repr, ToJson, FromJson

/-- Values attributable to this partner in the hypothetical sale.
    These four categories are mutually exclusive. -/
def receivables (ca : Bool) (h : Hot) :=
  h.ordinaryReceivablesAndRecapture + (if ca then 0 else (h.foreignStock1248+h.naturalResources1254:Nat))
def localReceivables : Article "CA:17855" := ⟨direct (fun _ => true) (receivables true)⟩

structure Sale where
  cashAndValue : Nat
  debtFreed : Nat
  sellingCosts : Nat
  taxBasis : Nat
  fs : Hot
  deriving Repr, ToJson, FromJson

structure Gain where
  amountRealized : Int
  ordinary : Int
  capital : Int
  deriving Repr, ToJson, DecidableEq

def onTransfer (ca : Bool) (p : Sale) :=
  let total := (p.cashAndValue:Int)+p.debtFreed-p.sellingCosts
  let ordinary := receivables ca p.fs+p.fs.inventory
  Gain.mk total ordinary (total-p.taxBasis-ordinary)
def disposition : Article "US:741" := ⟨direct (fun _ => true) (onTransfer false)⟩

def appreciated (value basis : Nat) := decide (5*value > 6*basis)
structure Exchange where
  disproportionateAfterLookThrough : Bool
  returnedContributionOr736a : Bool
  includesReceivable : Bool
  inventoryMarketExAvoidance : Nat
  inventoryBasisExAvoidance : Nat

def deemSale (s : Exchange) :=
  s.disproportionateAfterLookThrough && !s.returnedContributionOr736a &&
    (s.includesReceivable || appreciated s.inventoryMarketExAvoidance s.inventoryBasisExAvoidance)
def hotAssets : Article "US:751" :=
  ⟨direct (fun _ => true) (fun x : Sale ⊕ Exchange =>
    match x with | .inl t => Sum.inl (onTransfer false t).ordinary | .inr t => Sum.inr (deemSale t))⟩

theorem full_receipt (s : Sale) :
    let u := onTransfer false s
    let v := onTransfer true s
    u.ordinary+u.capital = u.amountRealized-s.taxBasis ∧
      v.ordinary+v.capital = u.ordinary+u.capital ∧
      u.ordinary = v.ordinary+s.fs.foreignStock1248+s.fs.naturalResources1254 := by
  simp [onTransfer,receivables]; omega

inductive Acquisition where
  | cost (includingDebt : Nat)
  | bequest (old market : Nat) (donatedBack : Bool) (ird : Nat)
  | gift (old value taxable giftTax : Nat)

def acquired : Acquisition → Wealth.Basis
  | .cost n => ⟨n,n⟩
  | .bequest old v back i => Wealth.inherited old (v-i) back
  | .gift c m t paid => Wealth.gifted c m t paid
def otherCost : Article "US:742" := ⟨direct (fun _ => true) acquired⟩

structure IndividualSale where
  us : Sale
  caBasis : Nat
  caOrdinary : Hot
  unitedLongTerm : Bool
  wages : Nat
  separateBothStatesAndNoOtherPreferencesQBIOrTaxConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure Paired where
  federal : Gain
  state : Gain
  owner : Personal.Output
  deriving Repr, ToJson

def transfer (x : IndividualSale) : Except String Paired := do
  let us := onTransfer false x.us
  let ca := onTransfer true {x.us with taxBasis := x.caBasis,fs := x.caOrdinary}
  if !x.separateBothStatesAndNoOtherPreferencesQBIOrTaxConfirmed ||
     min ca.ordinary us.ordinary < 0 || min ca.capital us.capital < -3000 ||
     x.wages < 60000 || (x.wages:Int)+us.ordinary+us.capital > 200000 then
    throw "Review direct share sale, mixed holding periods, special recapture, capital loss carries, SE, NIIT and QBI"
  let delta := ca.ordinary+ca.capital-us.ordinary-us.capital
  let owner := Payout.ordinaryOwner x.wages x.unitedLongTerm us.capital delta
  let h := {owner.base.household with otherIncome := us.ordinary}
  let r ← Personal.calculate {owner with base := {owner.base with household := h}}
  return ⟨us,ca,r⟩

def kumar (outlier := 0) : IndividualSale :=
  let amounts := Hot.mk 0 outlier 0 0
  ⟨⟨10000,15000,0,20000,amounts⟩,20000,amounts,true,120000,true⟩

theorem sale_publication :
    onTransfer false (kumar 0).us = ⟨25000,0,5000⟩ ∧
    onTransfer false (kumar 6000).us = ⟨25000,6000,-1000⟩ ∧
    onTransfer true (kumar 6000).us = ⟨25000,0,5000⟩ ∧
    appreciated 120000 100000 = false := by decide +kernel

structure Retiring where
  incomeMeasured : Bool
  propertyOther : Nat
  rawReceivables : Nat
  goodwill : Nat
  goodwillAgreement : Bool
  otherPayments : Nat
  generalPartner : Bool
  capitalMaterial : Bool
  deceased : Bool
  deriving Repr, FromJson, ToJson

structure ToSuccessor where
  distributive : Nat
  guaranteed : Nat
  property : Nat
  decedentIncome : Nat
  deriving Repr, DecidableEq, ToJson

def retire (x : Retiring) :=
  let ordinary := if x.generalPartner && !x.capitalMaterial
    then x.rawReceivables + (if x.goodwillAgreement then 0 else x.goodwill) else 0
  let receipt := x.otherPayments + ordinary
  ToSuccessor.mk (if x.incomeMeasured then receipt else 0) (if x.incomeMeasured then 0 else receipt)
    (x.propertyOther+x.rawReceivables+x.goodwill-ordinary) (if x.deceased then receipt else 0)

def payments : Article "US:736" := ⟨direct (fun _ => true) retire⟩
def posthumous : Article "US:753" := ⟨direct Retiring.deceased (fun s => (retire s).decedentIncome)⟩

theorem payment_parts (x : Retiring) :
    let q := retire x
    q.guaranteed+q.distributive+q.property =
      x.propertyOther+x.rawReceivables+x.goodwill+x.otherPayments ∧
    (x.deceased = true → q.decedentIncome = q.guaranteed+q.distributive) := by
  simp only [retire]; grind

def deathExit (agreement : Bool) (capital := false) : Retiring :=
  ⟨false,100000,25000,50000,agreement,15000,true,capital,true⟩

end TaxLaw.FirmPartner
