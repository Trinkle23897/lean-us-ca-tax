import TaxLaw.DepositedSecurity
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive LiabilityPeriod where
  | monthly | quarterly | otherLonger | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure SecurityAssessment where
  disposal : DepositDisposal
  subjectToPartOrArticle : Bool
  fuelUserOrVendor : Bool
  fuelSupplierOrWholesaler : Bool
  necessaryForCompliance : Bool
  reasonableAfterConsideringCircumstances : Bool
  period : LiabilityPeriod
  /-- §32103 uses estimated reporting-period tax. The other numerical caps use average liability. -/
  averagePeriodLiabilityCents : Nat
  showCause6070OrRevokedOrSuspended : Bool
  proposedCents : Nat
  lienSection : String
  propertyUnderLienCents : Nat
  boardAcceptsSufficiency : Bool
  timelyHistory : ComplianceHistory
  deriving Repr, ToJson, FromJson
def fuelSecurityCap (src : String) (q : SecurityAssessment) :=
  let triple := 3*q.averagePeriodLiabilityCents
  let lien := if src == "7486" then "7872" else "60445"
  let proved := q.lienSection == lien && q.boardAcceptsSufficiency &&
    triple ≤ min q.proposedCents 100000000 + q.propertyUnderLienCents
  if proved then min triple 100000000 else triple
def numericalSecurityLimit (src : String) :=
  ["6480.7","6701","38501","60401","7486","32103"].contains src
def securityLimit (src : String) (q : SecurityAssessment) : Option Nat :=
  let m := q.period == .monthly
  let l := q.averagePeriodLiabilityCents
  if src == "32103" then if q.period != .other then some (2*l) else none
  else if src == "6480.7" then if m then some (min (3*l) 50000000) else none
  else if src == "7486" || src == "60401" then if m then some (fuelSecurityCap src q) else none
  else if (src == "6701" || src == "38501") && (m || q.period == .quarterly) then
    let raised := src == "6701" && q.showCause6070OrRevokedOrSuspended
    let factor := if m then (if raised then 5 else 3) else (if raised then 3 else 2)
    some (min (factor*l) (if src == "6701" then 5000000 else 1000000))
  else none
def securitySubject (src : String) (q : SecurityAssessment) :=
  q.subjectToPartOrArticle && q.disposal.holder == agencyForSale src &&
    (src != "8951" || q.fuelUserOrVendor) && (src != "6480.7" || q.fuelSupplierOrWholesaler)
def permissibleSecurity (src : String) (q : SecurityAssessment) :=
  let minimum := if src == "32103" then 50000 else 0
  securitySubject src q && q.necessaryForCompliance &&
   (!specifiedLeadTime src || q.reasonableAfterConsideringCircumstances) && minimum ≤ q.proposedCents &&
   (!numericalSecurityLimit src || (securityLimit src q).any (q.proposedCents ≤ ·))
def requiresSecurityRelease (src : String) (q : SecurityAssessment) :=
  ["6701","7486","60401"].contains src && securitySubject src q && q.disposal.heldForThisAccount &&
    dutiesTimely .reportOrReturn q.timelyHistory && dutiesTimely .taxOrCollection q.timelyHistory
def trustTerms (src : String) (active : Bool) (asset : DepositAsset) :=
  let extra := match cessationCreditRule src with | none => "" | some n => " and §" ++ n
  [clause (active && trustSecurity src asset) False
     (Effect.instruction ("Hold in trust solely for the purposes of §" ++ src ++ extra ++ "."))]
def securityDemandTerms (src : String) (q : SecurityAssessment) :=
  let scope := securitySubject src q
  let limit := securityLimit src q
  let fuel := src == "60401" || src == "7486"
  let isBond := match q.disposal.asset with | .bond .. | .suretyBond .. => true | _ => false
  let validBond := !fuel || !isBond || qualifiedSurety q.disposal.asset
  let allowed := permissibleSecurity src q && validBond
  let held := scope && q.disposal.heldForThisAccount
  [clause allowed False (Effect.instruction (if numericalSecurityLimit src then
        "Set or vary security within the limits, regardless of form." else
        "May require security in the authorized amount and form.")),
   clause (scope && limit.isSome) False (.cents (limit.getD 0)),
   clause allowed False (.cents q.proposedCents),
   clause (scope && src == "32103") False (.instruction "Apply the $500 minimum and twice the estimated reporting-period tax maximum."),
   clause (scope && src == "6480.7") False (.instruction "Additional to any bond under §7486."),
   clause (scope && fuel && isBond) False (.instruction "Require an executed admitted surety bond payable to the state for faithful performance and all taxes, penalties and obligations."),
   clause (requiresSecurityRelease src q) False (.instruction "Release security after the timely three-year period."),
   clause (scope && q.necessaryForCompliance && !allowed) False (.review "Verify the amount, bond terms, period and circumstances.")] ++
    if src == "32103" then [] else trustTerms src held q.disposal.asset
def complianceSecurityRows (src route : String) (q : SecurityAssessment) : Plan Effect :=
  let scope := securitySubject src q
  let actor := agencyForSale src
  let security := securityDemandTerms src q
  let authority := authorizationToSell src actor scope q.disposal
  let sale := disposalConsequences src route actor scope q.disposal
  ⟨src,match src with
    | "32102" | "32103" | "7486" | "60401" => [security]
    | "6480.7" => [security,authority ++ sale]
    | "45102" | "46401" | "50108.2" | "55022" => [security ++ authority,sale]
    | _ => [security ++ authority ++ sale]⟩

inductive CessationStatus where
  | businessDiscontinued | ceasesToOperateUnderPart | ceasesToBeUserOrVendor | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure SecurityApplied where
  depositedUnder : String
  asset : DepositAsset
  heldByBoardAtCessation : Bool
  status : CessationStatus
  ceased : Date
  appliedToAccount : Option Date
  recipientOfLiability : Agency
  amountAppliedCents : Nat
  deriving Repr, ToJson, FromJson
def paymentByDeposit (src : String) (q : SecurityApplied) :=
  let event := if src == "8956" then CessationStatus.ceasesToBeUserOrVendor
    else if src == "7487" || src == "60406" then .ceasesToOperateUnderPart else .businessDiscontinued
  cessationCreditRule q.depositedUnder == some src && q.status == event && q.heldByBoardAtCessation &&
     q.recipientOfLiability == (if src == "7487" then .controller else .board) &&
     trustSecurity q.depositedUnder q.asset && q.ceased.valid && q.amountAppliedCents > 0 &&
     q.appliedToAccount.any (fun d => d.valid && q.ceased.stamp ≤ d.stamp)
def appliedSecurityRows (src : String) (q : SecurityApplied) : Plan Effect :=
  let applies := paymentByDeposit src q
  ⟨src,[[clause applies False (.instruction "Deem security applied to the account paid as of cessation."),
       clause applies False (.deadline q.ceased),clause applies False (.cents q.amountAppliedCents)]]⟩
def securityExample (src : String) : SecurityAssessment :=
  let office := agencyForSale src
  let sale := {bondDisposalExample with
     holder := office
     notice := bondDisposalExample.notice.map (fun n => {n with issuer := office})
     asset := if ["7486","60401","32102","32103"].contains src then .cash else .bond .unitedStates true
     saleMethod := .publicAuction
     sold := false}
  ⟨sale,true,true,true,true,true,.monthly,1000000,false,450000,"7872",100000,true,threeTimelyYears⟩
def appliedExample (src : String) : SecurityApplied :=
  let status := if src == "8951" then CessationStatus.ceasesToBeUserOrVendor
    else if src == "7486" || src == "60401" then .ceasesToOperateUnderPart else .businessDiscontinued
  ⟨src,.cash,true,status,⟨2025,3,1⟩,some ⟨2025,4,22⟩,if src == "7486" then .controller else .board,30200⟩
theorem security_ceiling_and_three_years :
    let q := securityExample "6701"
    securityLimit "6701" q = some 3000000 ∧
    securityLimit "6701" {q with showCause6070OrRevokedOrSuspended := true} = some 5000000 ∧
    securityLimit "38501" q = some 1000000 ∧ requiresSecurityRelease "6701" q ∧
    !requiresSecurityRelease "6701" {q with timelyHistory := {threeTimelyYears with throughExclusive := ⟨2024,12,31⟩}} :=
   by decide +kernel
theorem different_liens_and_creditors :
    let q := {securityExample "7486" with
       proposedCents := 100000000, averagePeriodLiabilityCents := 50000000, propertyUnderLienCents := 50000000}
    fuelSecurityCap "7486" q = 100000000 ∧ fuelSecurityCap "60401" q = 150000000 ∧
    paymentByDeposit "7487" (appliedExample "7486") ∧
    !paymentByDeposit "7487" {appliedExample "7486" with asset := .bond .unitedStates true} ∧
    paymentByDeposit "6815" {appliedExample "6701" with asset := .bond .unitedStates true} :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
