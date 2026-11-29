import TaxLaw.ExemptAcquisition
import TaxLaw.RollExtension
namespace TaxLaw.LevyAuthority
open SourceReading Procedure Merchants Lean
theorem even_order (c : Nat) : localCents true c % 2 = 0 ∧
 localCents true c ≤ c ∧ c ≤ localCents true c + 1 := by
 simp [localCents]
 omega
def attach (y : Nat) : Secured.Moment := ⟨⟨y,1,1⟩,1⟩
def below (limitCents amount : Nat) := decide (amount < limitCents ∧ limitCents ≤ 20000)
inductive Event where
 | openTax | certificateSold | paid | canceled | satisfiedBySale
 deriving ToJson,FromJson,Repr,DecidableEq
def ended : Event → Bool
 | .paid | .canceled | .satisfiedBySale => true
 | _ => false
def aged (unremoved powerRecorded : Bool) (start today : Secured.Moment) :=
 unremoved && !powerRecorded &&
   today.value ≥ (Secured.Moment.mk (months start.day 360) start.minute).value
structure Lien where
 fiscalYear : Nat
 ordinaryTaxableRealProperty : Bool
 valuationCents : Nat
 authorizedRatePpm : Nat
 localEvenCentOrder : Bool
 localLimitCents : Nat
 today : Secured.Moment
 event : Event
 powerRecorded : Bool
 deriving ToJson,FromJson,Repr
structure Outcome where
 principalAssessed : Nat
 underLimit : Bool
 scheduled : Secured.Moment
 conclusivePayment : Bool
 securedNow : Bool
 principalNotDischarged : Nat
 deriving ToJson,Repr,DecidableEq
def decideLien (n limit : Nat) (start today : Secured.Moment) (e : Event) (power : Bool) : Outcome :=
 let low := below limit n
 let pending := n>0 && !low && !ended e && start.value ≤ today.value
 let assumed := aged pending power start today
 ⟨n,low,start,assumed,pending && !assumed,if ended e || assumed then 0 else n⟩
def generalLien (x : Lien) : Except String Outcome :=
 if x.fiscalYear ≠ 2025 || !x.ordinaryTaxableRealProperty ||
   x.localLimitCents>20000 || !x.today.day.valid || x.today.minute>1439 then
   .error "Verify the fiscal year, ordinary lien, valuation, local rate, orders and date."
 else
   .ok (decideLien (localCents x.localEvenCentOrder (rollCents x.valuationCents x.authorizedRatePpm))
     x.localLimitCents (attach x.fiscalYear) x.today x.event x.powerRecorded)
theorem small_debt_stays (l n : Nat) (s t : Secured.Moment) (power : Bool)
 (hl : n < l) (hn : l ≤ 20000) :
 let r := decideLien n l s t .openTax power
 r.securedNow=false ∧ r.principalNotDischarged=n := by
 simp [decideLien,aged,below,ended,hl,hn]
theorem strict_limit (n : Nat) : below n n = false := by simp [below]
theorem certificate_sale_stays (l n : Nat) (s t : Secured.Moment) (power : Bool) :
 decideLien n l s t .certificateSold power = decideLien n l s t .openTax power := by rfl
theorem recorded_no_presumption (l n : Nat) (s t : Secured.Moment) (e : Event) :
 (decideLien n l s t e true).conclusivePayment = false := by simp [decideLien,aged]
def firstPayment (gross expenses debt : Nat) := min (gross-expenses) debt
theorem sale_priority (g e d : Nat) (h : e+d ≤ g) : firstPayment g e d=d := by
 unfold firstPayment
 omega
def setRates : Article "CA:2151" :=
  ⟨CivicProperty.institution "County supervisors fix county and district rates and levy state, county and district taxes as authorized."⟩
def computeRoll : Article "CA:2152" :=
  ⟨onFacts (fun q : Nat × List Nat × Bool =>
    let (value,rates,machine) := q
    (rollCents value rates.sum, machine, "Enter tax and installments separately and total columns. A replacement machine roll incorporates authorized adjustments."))⟩
def rollOrder : Article "CA:2152.5" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (timely,stillEffective,n) := q
    localCents (timely && stillEffective) n)⟩
def personalJudgment : Article "CA:2186" :=
  ⟨CivicProperty.institution "Tax has judgment effect against the person."⟩
def parcelSecurity : Article "CA:2187" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (principal,penalties,interest,redemption) := q
    principal+penalties+interest+redemption)⟩
def noRecord : Article "CA:2191.10" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (limitCents,principal) := q
    (below limitCents principal, principal))⟩
def calendar : Article "CA:2192" :=
  ⟨onFacts (fun q : Option Secured.Moment × Nat =>
    let (different,year) := q
    different.getD (attach year))⟩
def statePriority : Article "CA:2192.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (chapterReal,publicImprovement) := q
    chapterReal || publicImprovement)⟩
def officerProceeds : Article "CA:2192.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat × Nat =>
    let (official,taxSale,mortgageSale,g,e,d) := q
    if official && !taxSale && !mortgageSale then some (firstPayment g e d) else none)⟩
def executionEffect : Article "CA:2193" :=
  ⟨CivicProperty.institution "Execution effect against the property subject to the lien."⟩
def removeIf : Article "CA:2194" :=
  ⟨onFacts ended⟩
def presumption : Article "CA:2195" :=
  ⟨onFacts (fun q : Bool × Bool × Secured.Moment × Secured.Moment =>
    let (unremoved,power,s,t) := q
    aged unremoved power s t)⟩
def invalidNotice : Article "CA:2196" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (ownerProof,municipal,found) := q
    if ownerProof && municipal && found then some "Collector or deputy signs Removal of Invalid Lien with facts. Recorder records it and mails original to owner." else none)⟩
end TaxLaw.LevyAuthority
