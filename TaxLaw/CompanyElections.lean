import TaxLaw.JurisdictionFactors
namespace TaxLaw.CorpContact
open Lean
open California Enterprise Franchise

inductive BusinessAtFormation where
  | general
  | gold (inactiveNoMiningSince1950 : Bool)
  | mercury (inactiveNoMiningSince1971 : Bool) (consecutiveMonths : Nat)
  deriving Repr, ToJson, FromJson

def business : BusinessAtFormation → FormedFor
  | .general => .ordinary
  | .gold v => .gold v
  | .mercury v n => .quicksilver v n

structure Service where
  soleOwnerActiveUnderCombatOrHomelandDefenseOrderDuringYear : Bool
  trainingOrProcessingOnly : Bool
  permanentStationChange : Bool
  totalAttributedCAIncome : Nat
  gross24271 : Nat
  eligible24341Deductions : Nat
  ceasedUnderApplicableStandard : Bool
  deriving Repr, ToJson, FromJson

def member (s : Service) : Military :=
  ⟨s.soleOwnerActiveUnderCombatOrHomelandDefenseOrderDuringYear,
    s.trainingOrProcessingOnly,s.permanentStationChange,s.totalAttributedCAIncome,
    (s.gross24271 : Int)-s.eligible24341Deductions,s.ceasedUnderApplicableStandard⟩

theorem loss_iff (s : Service) :
    (member s).net24341 < 0 ↔ s.gross24271 < s.eligible24341Deductions := by
  simp [member]; omega

structure Filing where
  company : Corp.Corporation2025
  contacts : Contact
  formation : BusinessAtFormation
  military : Option Service
  separateOrdinaryNonfinancialNoOtherSpecialFloor : Bool
  deriving Repr, ToJson, FromJson

def facts (x : Filing) : Special :=
  {ordinary with businessWhenFormed := business x.formation, military := x.military.map member}

def creditFree (x : Corp.State) :=
  x.businessAboveTMT+x.businessBelowTMT+x.priorMinimumCredit+
    x.lowIncomeHousingCredit+x.unusedSpecialCreditAgainstAMT == 0

-- With no state credits, incorporate a special floor without
-- changing the established taxable-income, ACE or AMT bases.
def adjusted (original : CorporateLine) (floor : Nat) : CorporateLine :=
  let regular := max (floor : Int) (portion original.taxable 884)
  let amt := pos (original.tmt-regular)
  {original with minimum := floor, regular, credits := 0, amt, tax := regular+amt}

theorem before_and_after (c : CorporateLine) (m : Nat) :
    let z := adjusted c m
    z.tax = max (max (m:Int) ((884*z.taxable+5000)/10000)) z.tmt ∧
    z.taxable = c.taxable ∧ z.amti = c.amti ∧ z.tmt = c.tmt := by
  simp [adjusted,portion,nearest,pos]; omega

structure Result where
  inStateSales : Nat
  worldwideSales : Nat
  doesBusiness : Bool
  minimumAppliesBeforeExceptions : Bool
  serviceWaiver : Bool
  protectedSolicitation : Bool
  stateIncomeBeforeLoss : Int
  stateDeductionUS : Nat
  ca : CorporateLine
  us : Corp.FederalTax
  combined : Int
  deriving Repr, ToJson

def minimumDue (x : Filing) (doing : Bool) :=
  floor2025 x.company.state.activities doing (facts x)

def settle (x : Filing) (doing : Bool) (here : Int) : Result :=
  let c := x.company
  let a := c.state.activities
  let totals := (full a (shares x.contacts.sharesNotCounted)).sales
  let b := Corp.combine c here doing
  let floor := minimumDue x doing
  let ca := if floor = b.california.minimum then b.california else adjusted b.california floor
  let paid := Corp.deduct c.stateDeduction ca.tax
  let us := Corp.federal (c.operatingProfit+c.federalAdjustment+
    c.nonbusinessHere+c.nonbusinessElsewhere-paid) c.us
  ⟨totals.here,totals.total,doing,present a doing,(facts x).military.any (deployment 2025),
    b.protectedTrade,b.caBeforeLoss,paid,ca,us,ca.tax+us.netTax⟩

theorem ordinary_agrees (x : Filing) (doing : Bool) (here : Int)
    (same : (minimumDue x doing : Int) = (Corp.combine x.company here doing).california.minimum) :
    let b := Corp.combine x.company here doing
    let r := settle x doing here
    r.ca = b.california ∧ r.us = b.federal ∧ r.combined = b.netTax := by
  simp only [settle,same,↓reduceIte,true_and]
  exact ⟨rfl,rfl⟩

theorem federally_once (x : Filing) (does : Bool) (here : Int) :
    let c := x.company
    let s := settle x does here
    s.ca.minimum = minimumDue x does ∧
    s.stateDeductionUS = Corp.deduct c.stateDeduction s.ca.tax ∧
    s.us.beforeLoss+s.stateDeductionUS =
      c.operatingProfit+c.federalAdjustment+c.nonbusinessHere+c.nonbusinessElsewhere ∧
    s.combined = s.ca.tax+s.us.netTax := by
  simp only [settle,Corp.federal,adjusted]
  split <;> simp_all

theorem protected_minimum (x : Filing) (does : Bool) (here : Int)
    (ok : x.company.state.solicitation.any (Corp.protectedSale x.company.state.activities.incorporatedHere)) :
    (settle x does here).ca.tax = minimumDue x does := by
  simp only [settle,Corp.combine,Corp.assessed,ok,Bool.true_or,↓reduceIte]
  split <;> simp_all [adjusted,pos,portion,nearest] <;> omega
end TaxLaw.CorpContact
