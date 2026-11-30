import TaxLaw.ExemptionComponents
import TaxLaw.RestrictedOutlays

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open AnnualTaxLaw

inductive LobbyingKind where
  | legislation | campaign | grassroots | official | notifiedDues | none
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ExecutiveOfficial where
  | president | vice | whiteHouseOrTwoSeniorEOP | cabinetLevelOrDeputy | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ReacquiredStockExpense where
  | interest163 | debtAmortization | dividends561 | demandOnlyRIC | barred | none
  deriving Repr, DecidableEq, ToJson, FromJson

deriving instance Repr, ToJson, FromJson for Expense.BusinessItem, Expense.Current

structure Outlay162 where
  current : Expense.Current
  violation : AnnualTaxLaw.Settlement
  legislativeDays : List (Nat × Nat) := [] -- state and federal per diem by day
  sessionOrRecessUpToFourDays : Nat := 0
  attendedRecordedCommitteeOutOfSession : Nat := 0
  electedStateLegislator : Bool := false
  milesFromCapitol : Nat := 0
  memberOfCongressLiving : Bool := false
  temporaryFederalCrimeDutyCertified : Bool := false
  reservistAwayInService : Bool := false
  limitedGift170 : Bool := false
  publicOfficialBribeKickbackOrFCPA : Bool := false
  federalOrEnforcedStateCrimeOrLicensePayment : Bool := false
  ssaKickback : Bool := false
  charter1718Contribution : Nat := 0
  issueValue : Nat := 0
  lobbying : LobbyingKind := .none
  official : ExecutiveOfficial := .other
  supportingActivity : Bool := false
  hiredLobbyistOrDues : Bool := false
  annualInHouseWithoutOverhead : Nat := 0
  professionalDirectlyForOther : Bool := false
  purposeRestitution : Bool := false
  convictionOrPleaAndRelatedClayton4Action : Bool := false
  settlementOfAntitrust : Bool := false
  usDirectedForeignBroadcastWithReciprocalDenial : Bool := false
  reacquisition : ReacquiredStockExpense := .none
  harassmentOrAbuseNDASettlement : Bool := false
  relatedAttorneyFeesOfPayor : Bool := false
  deriving Repr, ToJson, FromJson

def lobbyDirect (p : Outlay162) :=
  p.lobbying== .legislation || (p.lobbying== .official && p.official != .other)

def lobbyingBar (p : Outlay162) :=
  p.lobbying== .notifiedDues || (!p.professionalDirectlyForOther &&
    (p.lobbying== .campaign || p.lobbying== .grassroots ||
      (lobbyDirect p && (p.hiredLobbyistOrDues || p.annualInHouseWithoutOverhead>2000))))

def deductibleOutlay (p : Outlay162) : Nat × Nat :=
  let blocked := p.limitedGift170 || p.publicOfficialBribeKickbackOrFCPA ||
    p.federalOrEnforcedStateCrimeOrLicensePayment || p.ssaKickback || lobbyingBar p ||
    p.usDirectedForeignBroadcastWithReciprocalDenial || p.reacquisition== .barred ||
    p.harassmentOrAbuseNDASettlement || p.relatedAttorneyFeesOfPayor || p.memberOfCongressLiving
  let x := p.current
  let item := match x.item with
    | .travel a t z n => Expense.BusinessItem.travel (a || p.reservistAwayInService)
                         (t || p.temporaryFederalCrimeDutyCertified) z n
    | other => other
  let allowed := Expense.beforeFurtherLimits false {x with item:=item}
  (if blocked then 0 else allowed-disallowedPayment p.violation, if p.convictionOrPleaAndRelatedClayton4Action then 3 else 1)

def ordinary162 (p : Outlay162) : List EstimateLine :=
  let item := match p.current.item with | .salary .. => 1 | .travel .. => 2 | .rent .. => 3 | _ => 0
  let a := deductibleOutlay p
  let value := fun b => fractionAtRow b a
  let deny := fun k => taxLine k "Disallowed here."
  let illegal := fun k => taxLine k "Disallow if Secretary meets §7454 burden."
  let policy := fun k => deny (lobbyingBar p && p.lobbying==k)
  let contact := fun k => metTest (p.lobbying== .official && p.official==k)
  let internal := lobbyDirect p && !p.hiredLobbyistOrDues
  let law := metTest (p.lobbying== .legislation)
  [value true,value (item==1),value (item==2),value (item==3),
   deny p.memberOfCongressLiving ++ taxLine p.temporaryFederalCrimeDutyCertified "Ignore one-year limit.",
   deny p.limitedGift170,illegal p.publicOfficialBribeKickbackOrFCPA,illegal p.federalOrEnforcedStateCrimeOrLicensePayment,
   deny p.ssaKickback,baseLine (p.charter1718Contribution>0) (p.charter1718Contribution-p.issueValue),
   deny (lobbyingBar p),policy .legislation,policy .campaign,policy .grassroots,policy .official,policy .notifiedDues,
   metTest (p.lobbying != .none),law,law,metTest p.professionalDirectlyForOther,
   metTest (internal && p.annualInHouseWithoutOverhead≤2000),baseLine internal p.annualInHouseWithoutOverhead,
   metTest p.hiredLobbyistOrDues,metTest (p.lobbying== .notifiedDues),
   deny (p.supportingActivity && lobbyingBar p),metTest (p.official != .other),
   contact .president,contact .vice,contact .whiteHouseOrTwoSeniorEOP,contact .cabinetLevelOrDeputy,
   taxLine (p.lobbying != .none) "See §6033(e)."]

def payments162 (p : Outlay162) : List EstimateLine :=
  let v := p.violation
  let denied := disallowedPayment v
  let grant := v.orderOrAgreementIdentifiesRestitutionOrCompliance && v.purposeIndependentlyEstablished &&
     !v.reimbursesInvestigationOrLitigation && !v.taxRestitutionWouldBeNondeductibleIfTimely
  let anti := fun b => rateAtRow (p.convictionOrPleaAndRelatedClayton4Action && b) 2 3
  let n := p.sessionOrRecessUpToFourDays+p.attendedRecordedCommitteeOutOfSession
  let election := p.electedStateLegislator && p.milesFromCapitol>50
  let allowance := fun (f : Nat × Nat → Nat) =>
    fractionLine (election && p.legislativeDays.length==n) (p.legislativeDays.map f).sum 10
  let state := fun (d : Nat × Nat) => min (10*d.1) (11*d.2)
  let broadcast := taxLine p.usDirectedForeignBroadcastWithReciprocalDenial "Advertisement deduction barred."
  let s := p.reacquisition
  let stock := fun k => metTest (s==k)
  [baseLine true denied,metTest grant,metTest v.purposeIndependentlyEstablished,
   metTest (grant && p.purposeRestitution),metTest (grant && !p.purposeRestitution),
   metTest v.orderOrAgreementIdentifiesRestitutionOrCompliance,metTest (grant && !v.taxRestitutionWouldBeNondeductibleIfTimely),
   taxLine (v.orderOrAgreementIdentifiesRestitutionOrCompliance && !v.purposeIndependentlyEstablished) "Identification insufficient.",
   metTest v.reimbursesInvestigationOrLitigation,metTest v.privateSuitCourtOrder,metTest v.taxesDue,
   metTest (v.recipientOrDirector != .privateActor),metTest (v.recipientOrDirector== .selfRegulator1256),
   metTest (v.recipientOrDirector== .regulationCoversSelfRegulatorEssentialToGovernment),
   anti true,anti (!p.settlementOfAntitrust),anti p.settlementOfAntitrust,
   metTest election,taxLine election "District residence is home.",
   allowance (fun d => max (10*d.2) (state d)) ++ missingEstimate (election && p.legislativeDays.length != n) "Supply each day.",
   allowance state,allowance (fun d => 10*d.2),taxLine election "Away from home on legislative days.",
   numbers election n,numbers election p.sessionOrRecessUpToFourDays,numbers election p.attendedRecordedCommitteeOutOfSession,
   metTest p.electedStateLegislator,taxLine (p.electedStateLegislator && p.milesFromCapitol≤50) "Exception unavailable.",
   taxLine false "Repealed.",broadcast,broadcast,taxLine (s== .barred) "Stock reacquisition deduction barred.",
   metTest (s != .none && s != .barred),metTest ([ReacquiredStockExpense.interest163,.debtAmortization,.dividends561].contains s),
   stock .interest163,stock .debtAmortization,stock .dividends561,stock .demandOnlyRIC]

def inHouse (spend : Nat) : Outlay162 :=
  {current := ⟨true,.other 900,false,false,false,false,false,false⟩,
   violation:={restitution true with amount:=0},lobbying:=.legislation,annualInHouseWithoutOverhead:=spend}

theorem whole_cost_at_lobbying_threshold :
    deductibleOutlay (inHouse 2000)=(900,1) ∧ deductibleOutlay (inHouse 2001)=(0,1) := by decide

end TaxLaw.IncomeDeductionsLaw
