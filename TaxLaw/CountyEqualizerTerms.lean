import TaxLaw.CountyAppealsMembers
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure BoardOffice where
  supervisorOrdinance : Bool
  votesForMember : Nat
  allSupervisors : Nat
  members : Nat
  clerkDesignatedThree : Bool
  original : Bool
  originalExpirationYears : List Nat
  currentSupervisorServed1601 : Bool
  supervisorsIncludingThisOne : Nat
  supervisorTermEnd : Option Date
  created : Date
  nextTermYear : Nat
  orderOfSelection : Nat
  vacancyEnds : Option Date
  expires : Date
  nominations : Date
  successorInOffice : Bool
  hearingBegan : Option Date
  asOf : Date
  deriving Repr, ToJson, FromJson
def initialSeptember (d : Date) :=
  let monday := nthMondayOnRoll d.year 9 1
  if monday.stamp>d.stamp then monday else nthMondayOnRoll (d.year+1) 9 1
def localTermRows (src : String) (x : BoardOffice) : Plan RegionalEffect :=
  let five := x.members == 5
  let direct := x.supervisorOrdinance && CountyEqualization.majority x.votesForMember x.allSupervisors
  let canServe := x.currentSupervisorServed1601 && x.supervisorsIncludingThisOne>0 && x.supervisorsIncludingThisOne≤2
  match src with
  | "1622.1" =>
    let staggered := x.originalExpirationYears.length == 5 && CountyEqualization.termsOk x.originalExpirationYears
    ⟨src,[regionalRow direct "Member approved by direct appointment in place of 1622 procedure.",
      parcelTest (direct && (x.members == 3 || (five && x.clerkDesignatedThree && (!x.original || staggered)))) ++
        regionalRow (direct && five) "Only clerk-designated panel of three may act. Three-year terms after staggered initial selection."]⟩
  | "1622.2" =>
    ⟨src,[regionalRow canServe "Supervisor may serve on appeals board.",
      deadlineOptionRow canServe (x.supervisorTermEnd.map fun d => RollRepair.earlier x.expires (some d))]⟩
  | _ =>
    let start := if x.original then initialSeptember x.created else nthMondayOnRoll x.nextTermYear 9 1
    let length := if x.original then 4-x.orderOfSelection else 3
    let regular := !five && x.vacancyEnds.isNone && (!x.original || (x.orderOfSelection≥1 && x.orderOfSelection≤3))
    let limit := x.supervisorTermEnd
    let hold := x.asOf.stamp>x.expires.stamp && limit.all (fun d => x.asOf.stamp≤d.stamp)
    let pending := x.hearingBegan.any (fun d => d.stamp<x.expires.stamp)
    ⟨src,[startsOn regular start ++
        dueOn regular (RollRepair.earlier (OwnerRedemption.dayBefore (nthMondayOnRoll (start.year+length) 9 1)) limit),
      dueOn x.vacancyEnds.isSome (RollRepair.earlier (x.vacancyEnds.getD x.expires) limit),
      regionalRow (!x.supervisorOrdinance) "Each supervisor nominates one per office at least 60 days early or upon vacancy. Presiding judge draws lots." ++
        parcelTest (!x.supervisorOrdinance && x.vacancyEnds.isNone && civilDay x.nominations+60≤civilDay x.expires),
      regionalRow (hold && !x.successorInOffice) "Continue until successor takes office.",
      regionalRow (hold && pending && DefaultSale.noticeWindow 1 60 x.expires x.asOf) "May continue for prior hearing."]⟩
def appointedSupervisor : BoardOffice :=
  ⟨true,3,5,3,true,true,[],true,2,some ⟨2026,12,31⟩,⟨2023,9,4⟩,2024,2,none,
   ⟨2026,9,6⟩,⟨2026,7,1⟩,true,some ⟨2026,8,10⟩,⟨2026,10,31⟩⟩
theorem after_first_september_monday :
    initialSeptember ⟨2024,9,2⟩ = ⟨2025,9,1⟩ ∧ initialSeptember ⟨2024,9,1⟩ = ⟨2024,9,2⟩ := by decide +kernel

structure RegionalBoard where
  agreement : CountyEqualization.Multicounty
  countyResolutionForCause : Bool
  approvalVotes : Nat
  supervisors : Nat
  singleLeadAppointed : Bool
  noticeToAllOn : Option Date
  effectiveWithdrawal : Date
  appealFiled : Date
  deriving Repr, ToJson, FromJson
def jointBoardRows (src : String) (x : RegionalBoard) : Plan RegionalEffect :=
  let p := x.agreement
  let active := CountyEqualization.active p.year
  let enough := active && p.representativesByCounty.length≥2
  let board := (CountyEqualization.multiResult p).operatingUnderSnapshot
  let ru := regionalRow board
  match src with
  | "1750" => ⟨src,[regionalRow active "Legislative findings.",
    regionalRow active "Supervisors or created appeals boards ordinarily constitute equalization board.",
    regionalRow enough "Participating supervisors may jointly create one or more appeals boards.",
    regionalRow active "Legislature supplies joint creation procedure under Article XIII section 16."]⟩
  | "1752" => ⟨src,[regionalRow enough "May establish joint taxable value equalization board.",
      ru "Joint board alone is equalization board during its existence."]⟩
  | "1753.1" => ⟨src,[regionalRow active "Participating counties set terms.",
      parcelTest (active && CountyEqualization.termsOk p.memberEndDates),
      regionalRow active "Apply January 1, 2017 versions of 1624, 1624.01 and 1624.02." ++
        parcelTest (active && p.jan2017EligibilityAndTrainingVerified),
      regionalRow (board && x.countyResolutionForCause && CountyEqualization.majority x.approvalVotes x.supervisors)
        "Appointing county may remove its representative."]⟩
  | "1754" => ⟨src,[ru (if x.singleLeadAppointed then "Common appointed clerk schedules and coordinates."
      else "Origin county clerk leads scheduling and coordination."),
      regionalRow (board && x.singleLeadAppointed) "Agreement allocates board costs and reimbursements."]⟩
  | _ =>
    let finalNoticeDay := x.noticeToAllOn.map fun d => Procedure.months d 24
    let mayLeave := board && p.withdrawalOrdainedAndResolved &&
      finalNoticeDay.any (fun d => d.stamp ≤ x.effectiveWithdrawal.stamp)
    let referred := mayLeave && p.priorCaseUndecidedAtTermination &&
      finalNoticeDay.any (fun d => x.appealFiled.stamp<d.stamp)
    ⟨src,[ru "Withdraw by termination ordinance." ++ startsOn mayLeave x.effectiveWithdrawal,
      ru "By resolution give participating counties two years' advance notice." ++
      regionalRow referred "Automatically refer for final determination to originating county equalization or successor board."]⟩
def jointHearingExample : RegionalBoard :=
  ⟨CountyEqualization.pact 2,true,3,5,false,some ⟨2023,10,2⟩,⟨2025,10,2⟩,⟨2025,9,18⟩⟩
end TaxLaw.StateProcedureLaw
