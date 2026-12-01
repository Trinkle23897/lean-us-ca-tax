import TaxLaw.CheckCorporatePredecessor
import TaxLaw.SubsidizedCategories
import TaxLaw.HousingTransfer

namespace TaxLaw.CheckCorporate.HousingDates
open Lean StatutoryCheck FinancingLaw
open California (Date)

inductive Edition where
  | old | ab480 | transition | joint
  deriving Repr, ToJson, DecidableEq

def textOn (day : Nat) : Edition :=
  if day < 20260101 then .old else if day < 20260930 then .ab480
  else if day < 20270101 then .transition else .joint

def Operates (day : Nat) : Edition → Prop
  | .old => day < 20260101
  | .ab480 => 20260101 ≤ day ∧ day < 20260930
  | .transition => 20260930 ≤ day ∧ day < 20270101
  | .joint => 20270101 ≤ day

theorem texts (day : Nat) (e : Edition) : textOn day = e ↔ Operates day e := by
  cases e <;> simp [textOn,Operates] <;> grind

/-- A constant-basis project, with an original allocation and no subsequent increases. -/
structure Year where
  building : EligibilityCA
  awardedCategory : Incentives.Plan
  ordinalCreditYear : Nat
  qualifiedBasisCents : Nat
  authorizedForYearCents : Nat
  unusedFromPriorPeriodsCents : Nat
  availableTaxCents : Nat
  deriving Repr, ToJson, FromJson

def currentFacts (q : Year) :=
  1990 ≤ q.building.inService && q.building.inService ≤ 2025 &&
  q.building.initialAllocation ≤ 2025 && q.building.qualifiedBuilding &&
  candidateCA q.building q.awardedCategory && Incentives.validOld q.awardedCategory &&
  q.ordinalCreditYear > 0

structure Credit where
  percentagesBP : List Nat
  thisYearCents : Nat
  appliedCents : Nat
  carryUntilExhaustedCents : Nat
  deriving Repr, ToJson, DecidableEq

def annual (q : Year) :=
  let r := Incentives.localRate false q.awardedCategory q.ordinalCreditYear
  let g := min q.authorizedForYearCents (DRD.ratio r 10000 q.qualifiedBasisCents)
  let p := carryState (q.unusedFromPriorPeriodsCents + g,q.availableTaxCents)
  Credit.mk (Incentives.rates false q.awardedCategory) g p.1 p.2

def Granted (q : Year) (v : Credit) :=
  let rates := Incentives.rates false q.awardedCategory
  let nominal := (Incentives.localRate false q.awardedCategory q.ordinalCreditYear *
    q.qualifiedBasisCents + 5000) / 10000
  v.percentagesBP = rates ∧
  (Incentives.validOld q.awardedCategory → v.percentagesBP.length = 4 ∧
    v.percentagesBP.sum = aggregateBps q.awardedCategory) ∧
  v.thisYearCents ≤ nominal ∧ v.thisYearCents ≤ q.authorizedForYearCents ∧
  (v.thisYearCents = nominal ∨ v.thisYearCents = q.authorizedForYearCents) ∧
  v.appliedCents + v.carryUntilExhaustedCents = v.thisYearCents + q.unusedFromPriorPeriodsCents ∧
  v.appliedCents ≤ q.availableTaxCents ∧ (0 < v.carryUntilExhaustedCents → v.appliedCents = q.availableTaxCents)

theorem credit_and_balance (q : Year) (v : Credit) : annual q = v ↔ Granted q v := by
  have h := aggregate_fixed false q.awardedCategory (Incentives.rates false q.awardedCategory)
  simp [firstAndResidual] at h
  cases v
  simp [Granted,annual,DRD.ratio,carryState]
  grind

/-- One proposed sale of allowed credit. Timing describes the election,
which can precede receipt of the credit itself. -/
structure Offer where
  preliminaryYear : Nat
  electionDate : Date
  withOriginalApplication : Bool
  filedAsPrescribed : Bool
  finalAmountAlreadyAllocatedWhenElecting : Bool
  electionRevoked : Bool
  offeredToUnrelatedParty : Bool
  allowedOnSellersReturn : Bool
  availableCents : Nat
  faceCents : Nat
  priceCents : Nat
  deriving Repr, ToJson, FromJson

def documented (insurance : Bool) (q : Offer) :=
  q.electionDate.valid && (salesYear q.electionDate || q.preliminaryYear == 2025) &&
  20250101 ≤ q.electionDate.stamp && q.electionDate.stamp < 20280101 &&
  !(insurance && q.allowedOnSellersReturn)

def trading (q : Offer) :=
  let first := if q.electionDate.stamp < 20260101 then q.withOriginalApplication else q.filedAsPrescribed
  Incentives.sellable q.preliminaryYear
    (first && !q.finalAmountAlreadyAllocatedWhenElecting && !q.electionRevoked)
    q.offeredToUnrelatedParty q.allowedOnSellersReturn q.availableCents q.faceCents q.priceCents

def Permitted (q : Offer) :=
  2016 ≤ q.preliminaryYear ∧ ¬q.finalAmountAlreadyAllocatedWhenElecting ∧ ¬q.electionRevoked ∧
  ((Operates q.electionDate.stamp .old ∧ q.withOriginalApplication) ∨
    (20260101 ≤ q.electionDate.stamp ∧ q.filedAsPrescribed)) ∧
  ¬q.allowedOnSellersReturn ∧ q.offeredToUnrelatedParty ∧
  0 < q.faceCents ∧ q.faceCents ≤ q.availableCents ∧ 80*q.faceCents ≤ 100*q.priceCents

theorem first_election (q : Offer) : trading q ↔ Permitted q := by
  simp [trading,Incentives.sellable,Permitted,Operates]
  grind

inductive Issue where
  | offset (q : Year)
  | sell (q : Offer)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | creditedUnder2025Text (v : Credit)
  | firstSaleElection (underText : Edition) (requestedOperative : Bool) (termsPermitSale : Bool)
  deriving Repr, ToJson, DecidableEq

def projectGap := "核实 2025 年已获分配项目的单一类别、对应联邦比率和抵免期序号"
def offerGap := "核实出售选择时点。§12206 没有平行的已报抵免出售禁令，已用部分另核"

def calculate (insurance : Bool) (requested : Edition) : Issue → Outcome Answer
  | .offset q => requireFacts (currentFacts q) projectGap <| .ordinary (.creditedUnder2025Text (annual q))
  | .sell q =>
    let day := textOn q.electionDate.stamp
    requireFacts (documented insurance q) offerGap
      (.special (.firstSaleElection day (day == requested) (trading q)))

def Terms (insurance : Bool) (requested : Edition) (q : Issue) (y : Outcome Answer) :=
  match q with
  | .offset q => Supported (currentFacts q) projectGap
      (∃ v, Granted q v ∧ y = Outcome.ordinary (Answer.creditedUnder2025Text v)) y
  | .sell q => Supported (documented insurance q) offerGap
      (∃ day r p, Operates q.electionDate.stamp day ∧
        (r = true ↔ Operates q.electionDate.stamp requested) ∧
        (p = true ↔ Permitted q) ∧ y = Outcome.special (Answer.firstSaleElection day r p)) y

theorem compare_years (insurance : Bool) (requested : Edition) (q : Issue) (y : Outcome Answer) :
    calculate insurance requested q = y ↔ Terms insurance requested q y := by
  cases q with
  | offset q =>
    apply supported Iff.rfl
    simp [←credit_and_balance,eq_comm]
  | sell q =>
    apply supported Iff.rfl
    simp only [←texts,←first_election]
    constructor
    · intro h
      exact ⟨_,textOn q.electionDate.stamp == requested,trading q,rfl,by simp,Iff.rfl,h.symm⟩
    · rintro ⟨_,r,p,rfl,hr,hp,rfl⟩
      grind

def offer : Offer := ⟨2025,⟨2026,1,2⟩,false,true,false,false,true,false,500000,400000,320000⟩
def fourth : Year := ⟨{exampleAward.1 with initialAllocation := 2022, inService := 2022},
  exampleAward.2,4,10000000,200000,12000,45000⟩

def credit (insurance : Bool) (requested : Edition) := rule
  (Terms insurance requested) (calculate insurance requested) (compare_years insurance requested)
  (if requested == .transition then .sell offer else .offset fourth)

theorem project_survives_later_procedure :
    trading {offer with electionDate := ⟨2025,12,31⟩} = false ∧
    trading offer = true ∧
    trading {offer with priceCents := 319999} = false ∧
    trading {offer with finalAmountAlreadyAllocatedWhenElecting := true} = false ∧
    textOn 20260929 = .ab480 ∧ textOn 20260930 = .transition ∧ textOn 20270101 = .joint ∧
    (annual fourth).thisYearCents = 94000 ∧ (annual fourth).carryUntilExhaustedCents = 61000 ∧
    (annual {fourth with ordinalCreditYear := 5}).appliedCents = 12000 := by decide +kernel
end TaxLaw.CheckCorporate.HousingDates
