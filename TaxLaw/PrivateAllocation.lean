import TaxLaw.NonpurposeInvestment
namespace TaxLaw.BondLaw
open Lean
inductive File where
 | industrial (plant : Producer)
 | loans (education : EducationalIssue)
 | redevelopment (area : Revitalization)
 | charitable (owner : Charity)
 deriving Repr,FromJson,ToJson
def File.expected : File → Alt.Purpose
 | .industrial _=>.smallIssue | .loans _=>.studentLoan | .redevelopment _=>.redevelopment
 | .charitable _=>.charity501c3
def File.objective : File → Objective
 | .loans _=>.student | .redevelopment _=>.redevelopment | _=>.other
def File.decision : File → Option Bool
 | .industrial x=>some (smallBond x)
 | .loans x=>some (tuitionBond x)
 | .redevelopment x=>areaWorks x
 | .charitable x=>some (specialCharity x)
def File.checks (day : California.Date) (gross net : Nat) : File → Bool
 | .industrial x=>x.costs.net==net && x.costs.atDate.issued==day &&
    !x.status.issuedBy1986 && !x.status.refinancedIncludingSeries && x.totalFaceAfterAggregation≥gross &&
    x.costs.atDate.testOn.valid2025 && day.stamp≤x.costs.atDate.testOn.stamp
 | .loans x=>x.net==net && x.proceeds==gross && x.loans.all (fun a=>
       a.parent428BorQualifyingHealthLoansWithinAssistance≤a.otherAvailableAssistance) &&
    (x.loans.map Attendance.loan).sum≤net
 | .redevelopment x=>x.net==net
 | .charitable x=>x.net==net && x.issued==day && x.private141 && !x.alternateFacilityOrRedevelopmentUnder146
structure PrivateCase where
 file : File
 state : String
 activity : Alt.PrivateUse
 net : Nat
 prior : Taken
 allocation : Nat
 reservedYears : List CarryLot
 publicApprovals : PublicVote
 conditions : Issue.General
 investment : Issue.Arbitrage
 process : Issue.Compliance
 interest : Nat
 borrowingCost : Nat
 wage : Nat
 soleClassMunicipalIssuerInOwnStateUsesAllPeriodsAmountsAndDatesConfirmed : Bool
 deriving Repr,FromJson,ToJson
def issuerDebts (x : PrivateCase) : CarryClaim :=
 ⟨2025,x.file.objective,false,x.reservedYears,x.activity.proceeds⟩
def volumeInfo (x : PrivateCase) (p : Nat) : Issue.Volume :=
 let v:=issuerDebts x
 ⟨p,x.allocation,reducesCap x.prior, v.needed-(consumed v).2.2.2,x.activity.proceeds,true⟩
def assessAll (x : PrivateCase) : SharedTests :=
 ⟨{x.conditions with issuerAndHostPublicApproval:=approved147 x.publicApprovals},x.file.expected,0,x.activity.proceeds,x.net⟩
def volumeClass (x : PrivateCase) : VolumeClass := ⟨x.file.expected,0,false⟩
-- Ordinary private issues at par. No other exclusion, cure,
-- current refunding, past interest accrual or AMT-only expense.
def initialDebt (x : PrivateCase) (p : Nat) (status : Bool) : Alt.Bond :=
 ⟨true,x.activity,if status then x.file.expected else .unqualified,
 consumes (volumeInfo x p,volumeClass x) && tests (assessAll x),
 fails148 (x.investment,x.activity.proceeds,false),Issue.general149 x.process,x.publicApprovals.issued,
 none,none,false,false,x.state=="California",false,x.interest,0⟩
theorem municipal_tests (x : PrivateCase) (p : Nat) (status : Bool) (priv : Alt.isPrivate x.activity) :
 Alt.exempt103 (initialDebt x p status) ↔
 status ∧ consumes (volumeInfo x p,volumeClass x) ∧ tests (assessAll x) ∧
 ¬fails148 (x.investment,x.activity.proceeds,false) ∧ Issue.general149 x.process := by
 have k:x.file.expected≠.unqualified:=by cases x.file <;>simp [File.expected]
 cases status <;>simp [initialDebt,Alt.exempt103,Alt.bars103,Alt.privateQualified,k,priv];grind
def withinRequest (x : PrivateCase) (p : Nat) :=
 let u:=x.activity
 let day:=x.publicApprovals.issued
 x.soleClassMunicipalIssuerInOwnStateUsesAllPeriodsAmountsAndDatesConfirmed && day.valid2025 &&
 x.file.checks day u.proceeds x.net && x.wage≥60000 && x.net>0 && x.net≤u.proceeds &&
 x.state != "Puerto Rico" && x.state != "District of Columbia" && Alt.isPrivate u &&
 !Alt.outputAcquisition u && u.privateUse≤u.proceeds && u.paymentOrSecurity≤u.proceeds &&
 u.privateLoansNotExcepted≤u.proceeds && u.disproportionateSecurity≤u.proceeds && Alt.disparate u≤u.privateUse &&
 (x.conditions.issuerAndHostPublicApproval==approved147 x.publicApprovals) &&
 !x.publicApprovals.ownerOperatorAirportOrHighSpeedRailIssuer &&
 x.process.daysUntilRefundedRedemption.isNone && reducesCap x.prior≤x.allocation &&
 x.allocation≤Issue.ceiling p && x.conditions.countedAcquisitionLand≤x.conditions.financedLand &&
 x.conditions.financedLand≤x.net && x.conditions.costsFinanced≤x.activity.proceeds
end TaxLaw.BondLaw
