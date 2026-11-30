import TaxLaw.TravelAndAwards

namespace TaxLaw.BusinessCreditsLaw
open Lean

def voucherTrip : CostTreatment → Option ExpenseTrip
  | .trip p => some p
  | _ => none

def voucherMeal : CostTreatment → Option HospitalityExpense
  | .hospitality q => some q
  | .trip p => p.separatelyStatedMeals
  | _ => none

def expenseKindAndGross : CostTreatment → UseOfExpense × Nat
  | .hospitality q => (q.how,Overhead.dollars q.line)
  | .trip q => (q.separatelyStatedMeals.map (fun f => (f.how,Overhead.dollars f.line))).getD (.ordinary,0)
  | .entertainmentFacility n e | .qualifiedTransportation n e => (e,n)
  | _ => (.ordinary,0)

def restrictions274 (x : BusinessVoucher) (deductible : Option Nat) : CreditRows :=
  let c := x.cost
  let meal := (voucherMeal c).getD ordinaryHospitality
  let trip := voucherTrip c
  let gift := match c with | .gift g => some g | _ => none
  let club := match c with | .ordinaryClubDues _ => true | _ => false
  let facility := match c with | .entertainmentFacility .. => true | _ => false
  let listed := match c with | .listed .. => true | _ => false
  let travel := trip.getD defaultTrip
  let abroad := travel.foreignBetweenNonDomesticEndpoints
  let t := travel.fare
  let (how,cost) := expenseKindAndGross c
  let exc := expressException how
  let pay := paymentForExpense how
  let excAmount := fullHospitalityException how cost
  let amount := deductible.getD 0
  let ready := deductible.isSome
  let sub := fun b => money (ready && b) amount
  [[sub true,requireReview (!ready) "Verify substantiation, separation, annual totals, year or compensation treatment"],
   [money (meal.line.ticketAmount > 0) meal.line.ticketAmount,note (Overhead.singleInvoice meal.line) "Indivisible entertainment charge"],
   [money facility cost],
   [note club "Membership and dues for facilities"],
   [note club "Sports, social and athletic club dues"],
   [note true "Include §212 activities in business test"],
   [sub club,note club "Ordinary business, social and recreation club dues disallowed"],
   [sub (match c with | .qualifiedTransportation .. => true | _ => false)],
   [sub gift.isSome,money gift.isSome 25,note gift.isSome "Per annual recipient, excluding qualifying incidentals"],
   [money (gift.any (fun g => g.currentCost ≤ 4 && g.identicalGenerallyDistributedPermanentBusinessMark)) 4],
   [note (gift.any (·.businessDisplayOnRecipientsPremises)) "Promotional display used on business premises"],
   [requireReview (gift.isSome && !x.partnershipOrSpousalGiftAggregationVerified) "Aggregate partnership and member gifts"],
   [note gift.isSome "Combine spouses for recipient ceiling"],
   [sub abroad],
   [note (abroad && !Overhead.allocates t) "Travel allocation exception"],
   [countWhen (abroad && t.durationForOneWeekRule ≤ 7) t.durationForOneWeekRule],
   [rateWhen (abroad && 4*t.nonbusinessDays < t.allocationDays) 2500],
   [note (trip.isSome && !abroad) "Domestic endpoints outside foreign allocation"],
   [note (needsProof274 c && !x.adequateRecordsCorroborationOrException) "Deny unsubstantiated deduction or credit"],
   [note trip.isSome "Substantiate travel, meals and lodging"],
   [note gift.isSome "Substantiate gift"],
   [note listed "§280F listed-property rule"],
   [note (needsProof274 c) "Evidence of amount, time, place or gift description, business purpose and relationship. Apply regulatory exceptions"],
   [money (exc > 0) excAmount],
   [note (exc == 1) "Employee food on premises excepted from entertainment restriction"],
   [money (exc == 2) excAmount],
   [money (pay.any (·.status != .neither)) excAmount],
   [note (pay.any (·.status != .neither)) "Specified individual subject to income inclusion limit"],
   [note (pay.any (·.status == .publicReporting)) "Section 16(a) reporting individual"],
   [note (pay.any (·.status == .ifPublicReporting)) "Equivalent reporting individual if equity publicly issued"],
   [note (pay.any (·.relatedIssuer267or707)) "Include related issuer"],
   [money (exc == 3) excAmount],
   [note (how == .clientReimbursement true true) "Employee expense reimbursed outside taxable compensation"],
   [note (how == .clientReimbursement false true) "Contractor accounts to customer"],
   [money (exc == 4) excAmount],
   [note (exc == 5) "Directly related meeting of employees, owners, agents or directors"],
   [note (exc == 6) "Direct and necessary cost of §501(c)(6) meeting"],
   [money (exc == 7) excAmount],[money (exc == 8) excAmount],
   [money (exc == 9) excAmount,note (exc == 9) "Report required compensation, prize or award even below $600"],
   [note (exc > 0) "Items under subsection (a) treated as expenses for exceptions"],
   [sub (match c with | .independentDeduction _ => true | _ => false)],
   [money (ready && facility) (cost-amount),note facility "Disallowed portion of facility is a personal-use asset"]]

def conventionRows (p : Option BusinessMeeting) (eligible : Option Nat) : CreditRows :=
  let x := p.getD {}
  let relevant := p.isSome
  let outside := relevant && !northAmericanMeeting x
  let proof := x.equallyReasonableAfterComparingMeetingSponsorAndMembership
  let cruise := relevant && x.onShip
  let signed := cruise && x.signedAndAttachedAttendeeProgramDaysHoursAndInformation
  let sponsor := cruise && x.signedAndAttachedSponsorScheduleHoursAttendedAndInformation
  let foreign := x.eligibleCaribbeanCountry
  let treaty := foreign && x.approvedExchangeAgreement
  [[money (outside && eligible.isSome) (eligible.getD 0),note outside "Direct active business and reasonable overseas choice required"],
   [note outside "Consider meeting purpose and activities"],
   [note outside "Consider sponsor purposes and activities"],
   [note outside "Compare member residences and other meeting venues"],
   [note outside "Consider other relevant evidence"],
   [note (outside && proof) "Comparable reasonableness established"],
   [money (cruise && eligible.isSome) (eligible.getD 0),note cruise "Direct relation to active trade required"],
   [note (cruise && x.registeredUS) "Vessel registered in United States"],
   [note (cruise && x.allPortsUSOrPossession) "Ports in United States or possessions"],
   [money cruise (2000-x.priorCruiseMeetingsForIndividual)],
   [note relevant "Determine meeting location and vessel status"],
   [note (relevant && x.northAmericanArea) "United States, possessions, Trust Territory, Canada or Mexico"],
   [note cruise "Include vessel inside or outside territorial waters"],
   [note relevant "Apply limits to payors as well as attendee"],
   [note x.otherPayorIncludibleAndReported "Except other payor for included and properly reported amount"],
   [requireReview (cruise && !attendanceProof x && !x.otherPayorIncludibleAndReported) "Attach both required written statements"],
   [note signed "Attendee signed and attached statement"],
   [note signed "Travel days excluding transfers and daily activity hours"],
   [note signed "Scheduled business program"],[note signed "Additional prescribed information"],
   [note sponsor "Sponsor officer signed and attached statement"],
   [note sponsor "Daily program"],[note sponsor "Attendee hours"],[note sponsor "Additional prescribed information"],
   [note (foreign && northAmericanMeeting x) "Treat eligible beneficiary country as North American"],
   [note treaty "Effective bilateral or multilateral information exchange agreement"],
   [note (foreign && !x.discriminatoryFindingInEffect) "No current discrimination finding"],
   [note foreign "Check Caribbean Basin beneficiary status"],
   [note treaty "Exchanges must meet statutory requirements"],
   [note treaty "Civil confidentiality exception requires both determinations"],
   [note treaty "Treasury finding after adequate negotiations"],
   [note treaty "Presidential national security determination"],
   [note treaty "Apply local nondisclosure limits to qualifying confidential information"],
   [note treaty "Requesting party determines civil purpose"],
   [note treaty "Apply §6103(k)(4) treaty disclosure rules"],
   [note foreign "Check Federal Register publications"],
   [note treaty "Publish presidential determination and reasons"],[note treaty "Publish Treasury determination and reasons"],
   [note foreign "Publish discrimination finding or termination"],
   [note (x.investmentActivity212 && !x.otherPayorIncludibleAndReported) "Deny deduction for §212 convention"]]

def achievementRows (c : CostTreatment) (v : Option Nat) : CreditRows :=
  let award := match c with | .award z => some z | _ => none
  let x := award.getD {}
  let yes := achievement x
  let plan := planAward x
  let safe := x.safetyAward
  let prop := x.property
  [[note (match c with | .listed _ true => true | _ => false) "Vehicle by nature permits only de minimis personal use"],
   [money (yes && v.isSome) (v.getD 0),requireReview (award.isSome && !yes) "Classify non-achievement item under other deduction and payroll rules"],
   [money yes x.earlierTotalCost],
   [money (yes && !plan) 400],[money plan 1600],
   [note yes "Employee achievement award"],
   [note (award.isSome && [RecognitionProperty.tangible,.approvedLimitedSelection].contains prop) "Qualifying tangible property"],
   [note yes "Employer confers a service or safety award"],
   [note x.meaningfulPresentation "Meaningful presentation"],
   [note x.noLikelyCompensation "No significant likelihood of disguised compensation"],
   [note (award.isSome && !yes) "Check excluded forms of award"],
   [note (prop == .moneyOrOpenGiftCard) "Cash, equivalent or open certificate",
    note (prop == .approvedLimitedSelection) "Only employer-approved limited selection of property"],
   [note (prop == .excludedBenefitOrSecurities) "Excluded benefits, tickets, vacations or securities"],
   [note plan "Written nondiscriminatory plan"],
   [fractional x.writtenNondiscriminatoryPlan x.candidateAggregateCost x.candidateNonNominalAwards,
    note (x.candidateAggregateCost > 400*x.candidateNonNominalAwards) "Reclassify earlier awards when annual average exceeds $400"],
   [note award.isSome "Exclude nominal and de minimis items where prescribed"],
   [note award.isSome "Apply partnership and member limits"],
   [countWhen (award.isSome && !safe) x.completedYears,note (yes && !safe) "Five completed years without award in current or prior four years"],
   [note (yes && safe) "Safety award eligible"],
   [countWhen safe x.recipientsEarlierThisYear,countWhen safe x.eligibleEmployees],
   [note (safe && x.managementClericalAdministrativeOrProfessional) "Excluded safety recipient class"]]

end TaxLaw.BusinessCreditsLaw
