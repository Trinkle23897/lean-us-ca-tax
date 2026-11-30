import TaxLaw.DeficitAndForeignCash

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
structure IncomeTax965 where
  regular : Nat
  allowedABD : Nat
  deriving Repr, ToJson, FromJson
def adjustedTax965 (r : IncomeTax965) := r.regular-r.allowedABD
inductive FirstSTrigger where
  | stillDeferred
  | lastSElectionExpired
  | businessEnded (secretaryConsentForInstallments : Bool)
  | partialOrFullTransfer (fractionOfLiability : Markets.Fraction) (effectiveAssumptionAgreement : Bool)
  deriving Repr, ToJson, FromJson
structure AnnualDeferral where
  unassessedBroughtIn : Nat
  amountOmittedOnAnnualReport : Nat
  firstEventThisYear : FirstSTrigger
  deriving Repr, ToJson, FromJson
structure TriggerLedger where
  assessed : Nat
  assumption : Nat
  future : Nat
  installmentsPermitted : Bool
  reportingPenaltyCents : Nat
  deriving Repr, ToJson, DecidableEq
def onFirstEvent965 (x : AnnualDeferral) : Option TriggerLedger := do
  let a := x.unassessedBroughtIn
  guard (x.amountOmittedOnAnnualReport ≤ a)
  let p := 5*x.amountOmittedOnAnnualReport
  match x.firstEventThisYear with
  | .stillDeferred => return ⟨0,0,a,false,p⟩
  | .lastSElectionExpired => return ⟨a,0,0,true,p⟩
  | .businessEnded ok => return ⟨a,0,0,ok,p⟩
  | .partialOrFullTransfer r assumeTax =>
    guard (r.valid && 0 < r.owned)
    let t := DRD.ratio r.owned r.total a
    if assumeTax then return ⟨0,t,a-t,false,p⟩
    else return ⟨t,0,a-t,true,p⟩
inductive TransitionAccount where
  | original
  | deferredS (current : AnnualDeferral)
  | triggeredEarlier (triggerYear assessed : Nat)
  | reitSpread
  deriving Repr, ToJson, FromJson
structure Current965 where
  originalReturnYear : Nat
  unextendedTaxPeriodReviewed : Nat
  originalFiled : Date
  actual : IncomeTax965
  without965AndRelatedDividends : IncomeTax965
  account : TransitionAccount
  timelyInstallmentElection : Bool
  previouslyPaidCents : Nat
  additionallyAssessed : Nat
  negligenceDisregardOrFraud : Bool
  event : Overseas.EarlyDue
  timelySeparateAccountAndCreditsVerified : Bool
  deriving Repr, ToJson, FromJson
def totalTransitionTax (x : Current965) := adjustedTax965 x.actual - adjustedTax965 x.without965AndRelatedDividends
def validCurrent965 (x : Current965) :=
  x.timelySeparateAccountAndCreditsVerified && x.originalFiled.valid &&
   (x.originalReturnYear == 2017 || x.originalReturnYear == 2018) &&
   x.originalFiled.year ≥ x.originalReturnYear && x.originalReturnYear ≤ x.unextendedTaxPeriodReviewed &&
   x.unextendedTaxPeriodReviewed ≤ 2025
def activeDeferral (x : Current965) : Option AnnualDeferral :=
  match x.account with
  | .deferredS s => some s
  | _ => none
def calendarInstallments965 (x : Current965) : Option Overseas.TransitionCase := do
  guard (validCurrent965 x)
  let year := x.unextendedTaxPeriodReviewed
  let total := totalTransitionTax x
  let (start,net,permit) ← match x.account with
    | .original => pure (x.originalReturnYear,total,true)
    | .deferredS a => do
      guard (a.unassessedBroughtIn ≤ total && x.additionallyAssessed == 0)
      let r ← onFirstEvent965 a
      pure (year,r.assessed,r.installmentsPermitted)
    | .triggeredEarlier atYear n => do
      guard (x.originalReturnYear ≤ atYear && atYear < year && n ≤ total)
      pure (atYear,n,true)
    | .reitSpread => none
  return ⟨permit && x.timelyInstallmentElection,start,year,net,0,x.previouslyPaidCents,x.event⟩
structure Current965Bill where
  installmentSchedule : Option Overseas.Installments
  assessedPrincipal : Nat
  payableRegularCents : Nat
  extraOnDemandCents : Nat
  remainingCents : Nat
  unassessed : Option TriggerLedger
  deriving Repr, ToJson, DecidableEq
def transitionLiability (x : Current965) : Option Current965Bill := do
  let a ← calendarInstallments965 x
  let rolls := a.timelyElection
  let s := Overseas.roll a
  let prorate := rolls && !x.negligenceDisregardOrFraud && !s.eventDue
  let due := if rolls then s.balanceDueCents else a.netWith*100-x.previouslyPaidCents
  let extra := x.additionallyAssessed*(if prorate then Overseas.cumulative s.instalment else 100)
  let later := (if rolls then s.laterCents else 0) + (100*x.additionallyAssessed-extra)
  guard (x.previouslyPaidCents ≤ a.netWith*100)
  return ⟨if rolls then some s else none,a.netWith,due,extra,later,(activeDeferral x).bind onFirstEvent965⟩
def election965H (x : Current965) : List Finding :=
  let r := transitionLiability x
  let s := r.bind Current965Bill.installmentSchedule
  let ok := s.isSome
  let cents := fun f => centsIf r.isSome ((r.map f).getD 0)
  let net := (r.map (·.assessedPrincipal)).getD 0
  let pct := fun p => centsIf ok (p*net)
  let n := amountIf r.isSome
  [n net ++ reviewIf (r.isNone && !(x.account matches .reitSpread)) "Check separate liability, election, agreement, prior payments and triggering event.",
   pct 8,
   pct 15,
   pct 20,
   pct 25,
   countIf ok ((s.map (·.instalment)).getD 0) ++ cents (·.payableRegularCents) ++ instructionIf ok "Pay at unextended return due date.",
   instructionIf (s.any (·.eventDue)) "Entire unpaid balance due at event or on day preceding petition." ++ cents (·.remainingCents) ++ instructionIf (ok && (x.event matches .saleSubstantiallyAll true)) "Assignee continues installments. Retain successor and joint liability checks.",
   cents (·.extraOnDemandCents) ++ cents (fun a => 100*x.additionallyAssessed-a.extraOnDemandCents),
   instructionIf ok "Timely prescribed election on original or permitted triggering-year return.",
   n (totalTransitionTax x),
   n (totalTransitionTax x),
   n (adjustedTax965 x.actual),
   n (adjustedTax965 x.without965AndRelatedDividends),
   instructionIf r.isSome "Recompute the counterfactual without §965.",
   instructionIf r.isSome "Remove income and deductions from DFIC dividends in the counterfactual.",
   n x.actual.allowedABD ++ n x.without965AndRelatedDividends.allowedABD]
def election965I (x : Current965) : List Finding :=
  let r := transitionLiability x
  let d := r.bind Current965Bill.unassessed
  let a := activeDeferral x
  let report := fun f => optionalAmount (d.map f)
  let event := a.map AnnualDeferral.firstEventThisYear
  let yes := fun p => instructionIf (d.isSome && p)
  let elect := r.any (·.installmentSchedule.isSome)
  let status := fun (p : FirstSTrigger → Bool) => d.isSome && event.any p
  let endOfBusiness := status (fun e => e matches .businessEnded _)
  let transfers := status (fun e => e matches .partialOrFullTransfer _ _)
  [report (·.assessed) ++ report (·.future),
   yes true "Test the first event for each unassessed liability.",
   instructionIf (status (fun e => e matches .lastSElectionExpired)) "Assess as of first day of first year outside S status.",
   instructionIf endOfBusiness "Asset transfer, liquidation, cessation or similar event triggers the full liability.",
   instructionIf transfers "Transfer includes transfer at death.",
   amountIf transfers ((d.map (fun v => v.assessed+v.assumption)).getD 0),
   report (·.assumption) ++ yes (d.any (·.assumption > 0)) "Transferee continues deferral. Transferor remains jointly and severally liable.",
   amountIf d.isSome (totalTransitionTax x),
   report (·.assessed),
   yes elect "Start a separate eight-installment schedule.",
   yes elect "Election by the triggering-year return deadline with extensions.",
   centsIf (elect && d.isSome) ((d.map (fun v => 8*v.assessed)).getD 0) ++ yes elect "First installment due without extensions.",
   instructionIf endOfBusiness "Asset disposition and cessation events require Secretary consent for installments." ++ yes (endOfBusiness && elect) "Consent established.",
   yes true "S corporation shares joint and several liability for deferred tax and additions.",
   yes true "Collection limitation begins no earlier than the trigger date.",
   yes true "Annual shareholder reporting through the assessment year.",
   amountIf d.isSome ((a.map (·.unassessedBroughtIn)).getD 0),
   centsIf d.isSome ((d.map (·.reportingPenaltyCents)).getD 0),
   yes true "Shareholder elected separately for this S corporation.",
   countIf d.isSome x.originalReturnYear,
   yes true "Check the prescribed original deferral-election statement."]
def triggeredShares965 (cause : FirstSTrigger) : Current965 :=
  ⟨2018,2025,⟨2019,10,15⟩,⟨145000,2600⟩,⟨115400,2600⟩,.deferredS ⟨29600,3000,cause⟩,true,0,0,false,.none,true⟩
def briefTriggerBill (cause : FirstSTrigger) :=
  (transitionLiability (triggeredShares965 cause)).map (fun b =>
    (b.assessedPrincipal,b.payableRegularCents,b.unassessed.map (fun t => (t.assumption,t.future,t.reportingPenaltyCents))))
theorem partial_trigger_assumption_and_consent :
    briefTriggerBill (.partialOrFullTransfer ⟨2,5⟩ false) = some (11840,94720,some (0,17760,15000)) ∧
    briefTriggerBill (.partialOrFullTransfer ⟨2,5⟩ true) = some (0,0,some (11840,17760,15000)) ∧
    briefTriggerBill (.businessEnded true) = some (29600,236800,some (0,0,15000)) ∧
    briefTriggerBill (.businessEnded false) = some (29600,2960000,some (0,0,15000)) :=
  by refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
