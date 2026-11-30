import TaxLaw.PaymentsFromForeignSellers
import TaxLaw.AppraisalWindow
import TaxLaw.Capital
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open TaxCode.Individual
open Withheld (FamilyPlan)

-- One entire property in California. Single nonresident alien all year,
-- living abroad, under 65, no disability or dependents. No treaty,
-- payroll, other receipts, §121, depreciation, installment, recapture,
-- AMT basis difference, prior carryover or other taxes. Only eligible
-- §164 income tax paid on this ECI is itemized federally. No state
-- itemized deduction. Neither government grants a standard deduction.
structure NonresidentSale where
  verifiedOrdinaryInvestmentNRAAsOnlyWorldwideGain : Bool
  verifiedBuyerSingleCashEscrowAndActualCredits : Bool
  acquired : Date
  conveyed : Date
  totalSalesPrice : Nat
  costBasisBoth : Nat
  sellingExpenses : Nat
  buyersUse : FamilyPlan
  federalMaximumCertificateCents : Option Nat
  stateGainCertificateCents : Option Nat
  usePrintedGrossFactor : Bool
  currentStatePaymentItemizableDollars : Nat
  deriving Repr, ToJson, FromJson

def directGain (s : NonresidentSale) :=
  s.totalSalesPrice - s.costBasisBoth - s.sellingExpenses

def nonresidentEscrow (s : NonresidentSale) : Withheld.Escrow :=
  let base := Withheld.transferHome s.totalSalesPrice true (!s.usePrintedGrossFactor)
  let method := match s.stateGainCertificateCents with
    | some n => Withheld.Choice593.alternative (directGain s) n
    | none => base.california.method
  {base with
    sale := {base.sale with home := s.buyersUse, maxCertifiedCents := s.federalMaximumCertificateCents}
    california := {base.california with method := method}}

-- Form 6251 line 6 in sixteenths of a dollar.
def propertyExcessQ (ordinary : Int) (amti netGain : Nat) :=
   max ordinary (16 * (min amti netGain : Nat) : Int)

theorem property_floor_iff (ordinary v : Int) (amti gain : Nat) :
    propertyExcessQ ordinary amti gain ≤ v ↔
      ordinary ≤ v ∧ (16*(amti:Int) ≤ v ∨ 16*(gain:Int) ≤ v) := by
  unfold propertyExcessQ
  omega

structure RealIncome where
  gainBoth : Nat
  longTerm : Bool
  stateTaxesDeductedUS : Nat
  usRegular : Nat
  excessOn6251Q : Int
  usAMT : Nat
  federalIncomeTax : Nat
  statePersonalCredit : Nat
  stateAMT : Nat
  californiaIncomeTax : Nat
  deriving Repr, ToJson, DecidableEq

def assessDirectGain (s : NonresidentSale) : RealIncome :=
  let n := directGain s
  let gain : Int := n
  let long := s.conveyed.stamp > (Procedure.months s.acquired 12).stamp
  let pref := if long then gain else 0
  let deduct := min s.currentStatePaymentItemizableDollars (B.saltCap .single gain).toNat
  let ti := max 0 (gain-deduct)
  let us := (C.regularTax .single ti pref).toNat
  let excess := propertyExcessQ (C.taxableExcessQ .single gain) n n
  let reg : TaxCode.Forms.ScheduleD.Inputs := ⟨.single,ti,0,pref,0,0⟩
  let alt := {reg with ti:=gain}
  let charge := Capital.tentativeQ excess reg alt
  let tentative := (roundDollar charge 1600).toNat
  let additional := tentative-us
  let person : Household := {filing:=.single,head:={age:=35}}
  let facts : California.Facts := {residence:=.nonresident ⟨gain,0⟩,items:={propertyPaid:=0}}
  let c := California.individual person facts gain 0 (some true)
  ⟨n,long,deduct,us,excess,additional,us+additional,c.exemptionCredit.toNat,c.amt.toNat,c.netTax.toNat⟩

theorem changed_use_same_return (s : NonresidentSale) (h : FamilyPlan) :
    assessDirectGain {s with buyersUse:=h} = assessDirectGain s := rfl

structure SettledSale where
  assessed : RealIncome
  federalHeldCents : Nat
  californiaHeldCents : Nat
  federalBalanceCents : Int
  californiaBalanceCents : Int
  deriving Repr, ToJson, DecidableEq

def settleDirect (a : RealIncome) (v : Withheld.Contract) : SettledSale :=
  ⟨a,v.usCents,v.caCents,afterClosing (100*a.federalIncomeTax) v.usCents,
                         afterClosing (100*a.californiaIncomeTax) v.caCents⟩

theorem sale_neither_double_credits_nor_nets_states (a : RealIncome) (v : Withheld.Contract) :
   let r := settleDirect a v
   r.federalBalanceCents + r.federalHeldCents = (100*a.federalIncomeTax:Nat) ∧
   r.californiaBalanceCents + r.californiaHeldCents = (100*a.californiaIncomeTax:Nat) := by
  simp [settleDirect,afterClosing]

def foreignGainRule (k : String) (s : NonresidentSale) : Option (Resolution SettledSale) := do
  guard (["US:871","US:897","US:1445","18662","US:33","19002"].contains k)
  guard (s.verifiedOrdinaryInvestmentNRAAsOnlyWorldwideGain &&
    s.verifiedBuyerSingleCashEscrowAndActualCredits && s.acquired.valid &&
    s.conveyed.valid2025 && s.acquired.stamp<s.conveyed.stamp && directGain s>0)
  let withheld ← (Withheld.atClosing (nonresidentEscrow s)).toOption
  guard (s.currentStatePaymentItemizableDollars ≤ (withheld.caCents+50)/100 &&
         s.currentStatePaymentItemizableDollars ≤ directGain s)
  let r := settleDirect (assessDirectGain s) withheld
  return .onlyWhen true r r

def onForeignSale (longTerm : Bool) (price : Nat) : NonresidentSale :=
  ⟨true,true,⟨if longTerm then 2023 else 2025,3,2⟩,⟨2025,11,3⟩,
    price,price-60000,10000,⟨90,180,135,270,true⟩,none,some 615000,false,6150⟩

def directTotals (x : NonresidentSale) :=
  (resolve (foreignGainRule "US:897") x).map fun r =>
    (r.assessed.federalIncomeTax,r.assessed.californiaIncomeTax,
     r.federalHeldCents,r.californiaHeldCents)

set_option maxRecDepth 90000 in
set_option maxHeartbeats 6400000 in
theorem one_more_dollar_same_gain :
   (directTotals (onForeignSale false 300000)).map (fun v => (v.1,v.2.2)) =
       some (13000,(0,615000)) ∧
   (directTotals (onForeignSale false 300001)).map (fun v => (v.1,v.2.2)) =
       some (13000,(3000010,615000)) := by decide +kernel

theorem both_prepaid (k : String) (x : NonresidentSale) (v : SettledSale) :
    resolve (foreignGainRule k) x=some v ↔ permits (foreignGainRule k) x v :=
  prescribed_effect (foreignGainRule k) x v
end TaxLaw.RealEstateLaw
