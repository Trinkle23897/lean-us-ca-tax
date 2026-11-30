import TaxLaw.PostponedInterests

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw Postponement
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure DueNow where
  changes : Repayment
  totalWithInterestCents : Nat
  determinedByController : Bool
  deriving Repr, ToJson, FromJson

def debtEvent (p : Program) (x : DueNow) :=
  if comesDue p x.changes then x.totalWithInterestCents else 0
def afterOccupantDeath (p : Program) (x : DueNow) : EstimateLine :=
  let r := x.changes
  let live := continues p r && !r.permittedSuccessorDiedOrMoved
  taxUnless r.died live "Death makes debt due." ++
    taxLine (r.permittedSuccessorDiedOrMoved || (p == .cooperative && r.disposalOfInterest))
      "End successor protection."

def dueLongInterest (cooperative : Bool) (x : DueNow) : List EstimateLine :=
  let r := x.changes
  let p := if cooperative then Program.cooperative else .possessory
  let due := fun test => installmentLine test x.totalWithInterestCents
  [installmentLine true (debtEvent p x),
   due (r.cessationNotMedical || r.disposalOfInterest || (!cooperative && r.termExpired)),
   afterOccupantDeath p x,
   due (r.borrowerBreachToSeniorHolder || if cooperative then r.breachRecognitionByEither else r.otherRequiredBreachToSenior),
   due r.erroneouslyGranted]
def dueMobile (x : DueNow) : List EstimateLine :=
  let r := x.changes
  let due := fun test => installmentLine test x.totalWithInterestCents
  [installmentLine true (debtEvent .manufactured x),due (r.cessationNotMedical || r.disposalOfInterest),
   afterOccupantDeath .manufactured x,due r.defaultToLegalOwnerOrJuniorLien,
   due r.laterTaxUnpaidOrTransferred,due r.erroneouslyGranted,due r.refinancing,due r.reverseMortgageProgram]

def availableRecovery (p : Program) (x : DueNow) : List EstimateLine :=
  let rights := recover p
  let active := x.determinedByController && x.totalWithInterestCents > 0
  [taxLine active "Controller may combine these remedies.",
   installmentLine (active && rights.demandClaimantEstateOrCoholder) x.totalWithInterestCents ++
     taxLine active "Demand payment from claimant, estate or specified co-owner.",
   taxLine (active && rights.directDGSSale)
     (if rights.directSeizure then "DGS may seize and sell pledged collateral." else "DGS may sell pledged collateral.") ++
     taxLine (active && rights.firstOfferSharesToCorporationAtMarket) "First offer shares to the corporation at fair market value.",
   taxLine (active && rights.requestAttorneyGeneral) "May request Attorney General recovery proceedings."]
def extendedRecovery (p : Program) (x : DueNow) : List EstimateLine :=
  availableRecovery p x ++
    [taxLine (x.determinedByController && x.totalWithInterestCents>0 && (recover p).additionalForeclosure)
      "May also invoke the incorporated enforcement and foreclosure provisions."]

/-- Dollar amounts in cents. Charge simple interest only on the outstanding
    principal during each whole-month interval. Use independently verified
    dates, government-code triggers, and settlement rounding. -/
structure LienAccount where
  principal : Nat
  interest : Nat
  deriving Repr, DecidableEq, ToJson, FromJson
def securedTotal (x : LienAccount) := x.principal+x.interest

structure LienActivity where
  monthsAtOpeningPrincipal : Nat
  newAdvanceAtClose : Nat
  paymentAtClose : Nat
  ftbNoticeOfAssistanceAtClose : Nat
  deriving Repr, ToJson, FromJson

structure LienReceipt where
  charged : Nat
  toInterest : Nat
  toPrincipal : Nat
  overpayment : Nat
  closing : LienAccount
  deriving Repr, DecidableEq, ToJson

def postLien (old : LienAccount) (x : LienActivity) : LienReceipt :=
  let added := interestForMonths old.principal x.monthsAtOpeningPrincipal
  let interest := old.interest+added
  let principal := old.principal+x.newAdvanceAtClose
  let credit := x.paymentAtClose+x.ftbNoticeOfAssistanceAtClose
  let i := min interest credit
  let p := min principal (credit-i)
  ⟨added,i,p,credit-i-p,⟨principal-p,interest-i⟩⟩

theorem allocated_before_principal (old : LienAccount) (x : LienActivity) :
    let r := postLien old x
    (securedTotal r.closing,r.overpayment) =
      accrue (securedTotal old) x.newAdvanceAtClose r.charged x.paymentAtClose x.ftbNoticeOfAssistanceAtClose ∧
    (r.toPrincipal > 0 → r.closing.interest = 0) ∧
    r.toInterest + r.toPrincipal + r.overpayment = x.paymentAtClose + x.ftbNoticeOfAssistanceAtClose := by
  simp only [postLien,securedTotal,accrue,Prod.mk.injEq]
  omega

def creditRows (x : LienAccount × LienActivity) : List EstimateLine :=
  let r := postLien x.1 x.2
  [installmentLine true (securedTotal r.closing) ++ installmentLine true r.overpayment]
def inheritedDebtRows (x : Bool × Nat × Nat) : List EstimateLine :=
  [installmentLine x.1 (x.2.1+x.2.2)]
def statementRows (x : Bool × LienAccount × Nat) : List EstimateLine :=
  [installmentLine x.1 (securedTotal x.2.1) ++ installmentLine x.1 (min 3000 x.2.2)]

structure PostponeAndRepay where
  claim : Application
  paidByController : Bool
  daysOrPeriodsVerifiedAsWholeMonths : Bool
  elapsedMonths : Nat
  cashRepayment : Nat
  notifiedAidCredit : Nat
  changes : Repayment
  otherAccelerationUnderGovernmentCode : Option Bool
  deriving Repr, ToJson, FromJson

structure HomeObligation where
  authorization : Payment
  repayment : Option LienReceipt
  rtcChapterTrigger : Option Bool
  payableNowCents : Option Nat
  deriving Repr, ToJson, DecidableEq

def homeObligation (x : PostponeAndRepay) : HomeObligation :=
  let c := evaluate x.claim
  if !x.paidByController || c.authorizedCents == 0 || !x.daysOrPeriodsVerifiedAsWholeMonths then
    ⟨c,none,none,none⟩
  else
    let z := postLien ⟨c.principalSecuredCents,0⟩ ⟨x.elapsedMonths,0,x.cashRepayment,x.notifiedAidCredit⟩
    let trigger := if c.program == .ordinary then none else some (comesDue c.program x.changes)
    let sum := securedTotal z.closing
    let payable := if trigger == some true then some sum else
      x.otherAccelerationUnderGovernmentCode.map (fun b => if b then sum else 0)
    ⟨c,some z,trigger,payable⟩

def askedChapter (k : String) (p : Program) :=
  ["20585","20586"].contains k ||
    match p with
    | .ordinary => ["20583","20584","20601","20602","20621","20622"].contains k
    | .cooperative => ["20627","20629","20630","20630.5","20634","20635"].contains k
    | .manufactured => ["20639.4","20639.6","20639.11"].contains k
    | .possessory => ["20640.3","20640.4","20640.6","20640.11"].contains k
    | .assistance => false
def deferAndRepayRule (k : String) (x : PostponeAndRepay) : Option (Resolution HomeObligation) := do
  guard (askedChapter k (track x.claim.home))
  let r := homeObligation x
  return .onlyWhen true r r

theorem deferAndRepay_cases (k : String) (x : PostponeAndRepay) (v : HomeObligation) :
    resolve (deferAndRepayRule k) x = some v ↔ permits (deferAndRepayRule k) x v :=
  prescribed_effect _ _ _
def deferralYear (a : Application) : PostponeAndRepay :=
  ⟨a,true,true,12,50000,0,survivor false,some false⟩
def ptpDue : DueNow := ⟨survivor false,420000,true⟩
theorem renewed_spouse_comparison :
    (homeObligation (deferralYear (movable false))).payableNowCents = some 370000 ∧
    (homeObligation (deferralYear (shareCase 8000))).payableNowCents = some 0 ∧
    (homeObligation {deferralYear (shareCase 8000) with otherAccelerationUnderGovernmentCode := none}).payableNowCents = none ∧
    (homeObligation (deferralYear (ceilingCase 2026 1))).repayment = none ∧
    (postLien ⟨370000,0⟩ ⟨12,0,0,0⟩).charged = 18500 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
