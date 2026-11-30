import TaxLaw.RegulatedIncomeAdjustments
import TaxLaw.InstallmentConsequences

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw

/-- One fixed-price sale. Aggregate balances of all eligible obligations
    issued in the same origination year before the §453A percentage. -/
structure ObligationYear where
  first : FirstYear
  disposed : Option Accounts.Note
  interest : Accounts.Large
  outstandingAtClose : Bool
  financial : Bool
  sCorporation : Bool
  dealerPayment : Nat
  interest453l3B : Nat
  yearsBegin : Nat
  firstAfterRevolving1987 : Bool
  ordinaryAdjustmentPeriod : Nat
  offsetFromFirst1990 : Nat
  old481 : Int
  deriving Repr, ToJson, FromJson

def corporateDeferralRate (x : ObligationYear) :=
  if x.sCorporation then (if x.financial then 350 else 150) else SmallFirm.cRate true x.financial

def businessInterestOnDeferral (p : ObligationYear) : Nat :=
  if p.outstandingAtClose then Accounts.surcharge p.interest (corporateDeferralRate p) 700 else 0

def deferredSalesHere (x : ObligationYear) : List Finding :=
  let a := installmentYear x.first
  let disp := x.disposed.bind noteDisposed
  let start := x.yearsBegin
  let revolver := start ≥ 1988 && x.firstAfterRevolving1987
  let later := start ≥ 1990
  let i := x.offsetFromFirst1990
  [optionalAmount a ++ balanceIf disp.isSome (disp.getD 0) ++
     reviewIf (a.isNone || (x.disposed.isSome && disp.isNone)) "Verify gain, character, recapture and debt basis.",
   instructionIf (start ≥ 1988) "Apply amended 1986 Act §811(c)(4), (6) and (7).",
   instructionIf (start ≥ 1988) "Observe the amended §812 exclusion.",
   instructionIf true "Use corresponding state references where incorporated sections refer outside Part 11.",
   instructionIf revolver "Former revolving credit installment treatment changes in the first year starting after 1987.",
   instructionIf revolver "Taxpayer initiated.", instructionIf revolver "FTB consent granted.",
   countIf revolver (min x.ordinaryAdjustmentPeriod 4),
   instructionIf later "§453C repealed for current-year dispositions.",
   amountIf (x.first.kind.electedEligibleLotsOrTimeshares && x.dealerPayment > 0) x.interest453l3B,
   instructionIf later "Use modified 1987 Act dates.",
   instructionIf later "§10202 covers current-year dispositions.",
   instructionIf later "§10204 covers current-year costs.",
   balanceIf (later && i < 2) x.old481,
   ratableAdjustment (later && i == 0) x.old481 2,
   ratableAdjustment (later && i == 1) x.old481 2,
   instructionIf later "Apply the 1988 Act §453A amendments.",
   amountIf (start == 2025) (businessInterestOnDeferral x) ++
     reviewIf (start != 2025 && x.outstandingAtClose) "Verify the statutory rate at the actual close.",
   ratioIf (start == 2025 && Accounts.relevant x.interest) (corporateDeferralRate x) 10000]

def leavingWithNote (x : Accounts.Depart) : List Finding :=
  let due := remainingReport x && !Accounts.skips x
  [countIf due x.lastTaxYear ++ amountIf due x.notYetReported,
   instructionIf (remainingReport x && Accounts.skips x) "No acceleration on this reorganization-party or exempt-cemetery transfer.",
   countIf due x.cessationDay ++ instructionIf due "Start the deficiency limitation and interest periods on cessation."]

def saleInOneYear (s : Bool) : ObligationYear :=
  let base := fixedSale false
  let sale := {base with sale := ⟨20000000,0,8000000,0,0,0⟩, principalBeyondDebt := 10000000}
  let gain := Accounts.profit sale.sale - Accounts.paidGain sale.sale sale.principalBeyondDebt
  ⟨sale,none,⟨20000000,false,false,false,true,10000000,gain⟩,true,false,s,0,0,2025,false,4,35,0⟩

theorem same_deferral_different_entity_rates :
    let p := saleInOneYear false
    installmentYear p.first = some 6000000 ∧
    Accounts.surcharge p.interest 2100 700 = 44100 ∧
    businessInterestOnDeferral p = 18564 ∧
    businessInterestOnDeferral (saleInOneYear true) = 3150 := by decide +kernel

structure LongStateContract where
  project : Alt.Contract
  nowComplete : Bool
  amended86 : Int
  amended87 : Int
  amended88 : Int
  amended89 : Int
  electEarlierContracts : Bool
  changedMethod : Bool
  federalLongTerm : Bool
  deriving Repr, ToJson, FromJson

def adjustsCompleted89 (co : Bool) (x : Alt.Contract) :=
  x.entered.stamp > 19890710 && (x.firstDayOfTaxYear.stamp < 19900101 ||
    (co && x.firstDayOfTaxYear.stamp == 19900101))

def longStateRows (co : Bool) (q : LongStateContract) : List Finding :=
  let x := q.project
  let start := x.firstDayOfTaxYear.stamp
  let entry := x.entered.stamp
  let done := q.nowComplete
  let a := start < 19870101 && entry > 19860228
  let b := start < 19900101 && entry > 19871013
  let c := start < 19900101 && entry > 19880620
  let d := adjustsCompleted89 co x
  let early := q.electEarlierContracts && entry ≥ 20180101 && x.lastDayOfTaxYear.stamp > 20180101
  let use := entry ≥ 20190701 || early
  let valid := Alt.validContract x && use
  let m := Accounts.inState x
  [ratioIf valid m.regularMinimumPCMpercent 100 ++
    instructionIf (valid && m.article56RequiresPCM) "Use percentage completion for AMT." ++
    reviewIf (!valid) "Verify date-specific contract and cost requirements.",
   instructionIf (start ≥ 19870101) "Apply 1986 Act §804(d).",
   balanceIf (done && a) q.amended86,
   instructionIf (start ≥ 19900101) "Apply 1987 Act §10203.",balanceIf (done && b) q.amended87,
   instructionIf (start ≥ 19900101) "Apply 1988 Act §5041.",balanceIf (done && c) q.amended88,
   instructionIf (start ≥ 19900101) "Apply 1989 Act §7621.",balanceIf (done && d) q.amended89,
   instructionIf (done && (a || b || c || d)) "For look-back assign each completion adjustment to its year of origin.",
   instructionIf use "Apply TCJA §13102(d).",
   instructionIf use "Apply the §13102(e)(3) transition." ++
     instructionIf (valid && Alt.smallContract x) "Eligible small contract exemption.",
   instructionIf (use && q.changedMethod) "Taxpayer initiated with FTB consent.",
   instructionIf use "Omit TCJA §13102(e)(1).",
   instructionIf early "Early application to qualifying contracts.",
   instructionIf q.federalLongTerm "Omit the 2015 amendments of §460(c)(6)(B)(ii)."]

def augustProject : LongStateContract :=
  ⟨Alt.firstPeriod true,false,0,0,0,0,false,false,false⟩

theorem state_regular_pcm_survives_federal_exception :
    (Alt.requiredMethod augustProject.project).regularMinimumPCMpercent = 0 ∧
    (Accounts.inState augustProject.project).regularMinimumPCMpercent = 70 := by decide +kernel

theorem january_1990_inclusive_only_for_company :
    let p := { augustProject.project with
        firstDayOfTaxYear := ⟨1990,1,1⟩, entered := ⟨1990,1,7⟩, lastDayOfTaxYear := ⟨1990,12,31⟩ }
    adjustsCompleted89 true p ∧ !(adjustsCompleted89 false p) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
