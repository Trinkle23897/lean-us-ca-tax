import TaxLaw.PropertySaleFunds

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

/-- Board dates give the elections for this year. Earlier termination is effective for all later years. -/
structure AdvanceElection where
  firstYear : Nat
  boardAdopted : Date
  asOf : Date
  boardEndsOn : Option Date
  petitionReceived : Option Date
  petitionEffectiveYear : Nat
  participatingDistricts : Nat
  joiningByResolution : Nat
  assessmentPrior : Bool
  assessmentOrder : Option (Date × Bool)
  alternativePrior : Bool
  auditorRecommends : Bool
  reserveOrder : Option (Date × Bool)
  currentSecured : Bool
  delinquent2627 : Bool
  supplemental75 : Bool
  supplementalIncluded : Bool
  annualParticipatingLevy : Nat
  delinquentParticipatingAtClose : Nat
  reserveBalance : Nat
  peakBeforeToday : Nat
  countyElectsRedirect : Bool
  deriving Repr, ToJson, FromJson
def countyPetitionEnds (p : AdvanceElection) :=
  let firstDay : Date := ⟨p.petitionEffectiveYear,7,1⟩
  let prior := p.petitionEffectiveYear > p.firstYear && paidByDate p.asOf p.petitionReceived &&
    p.petitionReceived.any fun d => p.boardAdopted.stamp≤d.stamp && d.stamp<firstDay.stamp
  SaleProceeds.requireEnd prior p.participatingDistricts p.joiningByResolution
def countyAdvances (p : AdvanceElection) :=
  let fy := Supp.fiscal p.asOf
  paidByDate p.asOf (some p.boardAdopted) && p.firstYear≤fy && p.boardAdopted.stamp≤(SaleProceeds.adoptedBy p.firstYear).stamp &&
    !paidByDate p.asOf p.boardEndsOn && !(countyPetitionEnds p && p.petitionEffectiveYear≤fy)
def countyRollIncluded (p : AdvanceElection) :=
  p.currentSecured || p.delinquent2627 || (p.supplemental75 && p.supplementalIncluded)
def advancedAssessments (p : AdvanceElection) :=
  match p.assessmentOrder with
  | none => p.assessmentPrior
  | some (day,elect) =>
    if paidByDate p.asOf (some day) && day.stamp≤(SaleProceeds.adoptedBy (Supp.fiscal p.asOf)).stamp
    then elect else p.assessmentPrior
def countyReserveLimit (p : AdvanceElection) (elect : Bool) : Date :=
  let fy := Supp.fiscal p.asOf
  if fy == 1993 && elect then ⟨1994,1,15⟩
  else if fy == 1994 && !elect && p.auditorRecommends then ⟨1995,6,30⟩
  else ⟨fy,10,31⟩
def alternativeCountyReserve (p : AdvanceElection) :=
  match p.reserveOrder with
  | none => p.alternativePrior
  | some (day,elect) =>
    if (!elect || p.auditorRecommends) && paidByDate p.asOf (some day) && Supp.fiscal day == Supp.fiscal p.asOf &&
      day.stamp ≤ (countyReserveLimit p elect).stamp then elect else p.alternativePrior
def redirectionOpen (p : AdvanceElection) :=
  !alternativeCountyReserve p && 100*max p.peakBeforeToday p.reserveBalance ≥ p.annualParticipatingLevy
def advanceElectionRows (src : String) (p : AdvanceElection) : Plan RegionalEffect :=
  let active := countyAdvances p
  let alt := alternativeCountyReserve p
  let ok := active && (alt == (src=="4703.2"))
  let closing := ok && p.asOf.month==6 && p.asOf.day==30
  let quarter := SaleProceeds.atLeastQuarter p.delinquentParticipatingAtClose
  let election := p.firstYear==1993 || p.firstYear==1994
  let reserve := regionalRow ok "Establish tax losses reserve."
  let loss := regionalRow ok "Cover only lien losses due to special sales of defaulted property."
  let accounts := regionalRow ok "Auditor and treasurer track accrued apportionments. Auditor tracks secured receivables including §2627."
  let rows := match src with
  | "4701" => [regionalRow true "Alternative county and subdivision apportionment simplifies levies and permits flexible cash use.",
    regionalRow (countyRollIncluded p) "Included on secured roll for this chapter."]
  | "4702" => [dueOn (!election) (SaleProceeds.adoptedBy p.firstYear) ++ parcelTest active ++
    regionalRow (countyPetitionEnds p) "Board must discontinue by order." ++ startsOn (countyPetitionEnds p) ⟨p.petitionEffectiveYear,7,1⟩,
    dueOn election (SaleProceeds.adoptedBy p.firstYear)]
  | "4702.5" => [regionalRow active "Board may include or discontinue assessments by resolution." ++
    dueOn active (SaleProceeds.adoptedBy (Supp.fiscal p.asOf)),
    regionalRow (active && advancedAssessments p && countyRollIncluded p && !p.delinquent2627) "Apportion current assessments like taxes."]
  | "4703" => [reserve,loss ++ regionalRow (ok && redirectionOpen p) "May credit further amounts to county general fund for balance of year.",accounts]
  | _ => [dueOn active (countyReserveLimit p true) ++ dueOn active (countyReserveLimit p false) ++
    regionalRow ok "Alternative continues until rescinded. File adoption resolution with auditor, treasurer and collector.",
    reserve,loss ++ regionalRow closing "Minimum whole cents, reserve deficiency and excess transferable at close." ++
    regionalAmount closing quarter ++ regionalAmount closing (quarter-p.reserveBalance) ++
    regionalAmount closing (SaleProceeds.transferable p.reserveBalance p.delinquentParticipatingAtClose),accounts]
  ⟨src,rows⟩
def advanceCounty (alt : Bool) : AdvanceElection :=
  ⟨2020,⟨2020,7,15⟩,⟨2026,6,30⟩,none,some ⟨2026,6,30⟩,2026,9,6,false,some (⟨2025,7,12⟩,true),
    false,true,some (⟨2025,10,31⟩,alt),true,false,false,false,300000000,10000001,2900000,3000000,true⟩
theorem petition_at_two_thirds :
    countyAdvances (advanceCounty false) = true ∧ redirectionOpen (advanceCounty false) = true ∧
    countyAdvances {(advanceCounty false) with asOf := ⟨2026,7,1⟩} = false ∧
    redirectionOpen (advanceCounty true) = false := by decide +kernel

/-- Unspent credit and prior outstanding advances measure one fund immediately before the new receipt. -/
structure AdvancedLevy where
  election : AdvanceElection
  rollComplete : Bool
  taxExtended : Nat
  assessmentExtended : Nat
  uncollectedCredit : Nat
  previousAdvancesOutstanding : Nat
  boardCashAvailable : Nat
  requestedAdvance : Nat
  principalReceivedAfterDraw : Nat
  relatedDelinquentPenalties : Nat
  financedByBondOrInvestment : Bool
  delinquentListAndAccount : Nat × Nat
  defaultListAndAccount : Nat × Nat
  priorReceivable : Nat
  chargesCanceledAtSale : Nat
  deriving Repr, ToJson, FromJson
def drawAgainstCounty (p : AdvancedLevy) :=
  min (p.uncollectedCredit-p.previousAdvancesOutstanding) (min p.boardCashAvailable p.requestedAdvance)
def advancedLevyRows (src : String) (p : AdvancedLevy) : Plan RegionalEffect :=
  let e := p.election
  let active := countyAdvances e
  let ok := active && countyRollIncluded e && p.rollComplete
  let credit := p.taxExtended + (if advancedAssessments e then p.assessmentExtended else 0)
  let valid := ok && p.uncollectedCredit≤credit && p.previousAdvancesOutstanding≤p.uncollectedCredit &&
    p.principalReceivedAfterDraw≤p.uncollectedCredit
  let draw := drawAgainstCounty p
  let advanced := draw+p.previousAdvancesOutstanding
  let repaid := min advanced p.principalReceivedAfterDraw
  let bond := p.financedByBondOrInvestment && advanced>0
  if src == "4709" then ⟨src,[regionalRow active "Auditor reconciles completed §2627 delinquent roll then §3442 default list after declaration." ++
    parcelTest (ok && p.delinquentListAndAccount.1==p.delinquentListAndAccount.2 && p.defaultListAndAccount.1==p.defaultListAndAccount.2),
    regionalAmount active (p.priorReceivable-p.chargesCanceledAtSale) ++
      seek (active && p.chargesCanceledAtSale>p.priorReceivable) "Verify sale-date receivable adjustment."]⟩
  else ⟨src,[regionalRow ok "Credit each fund immediately. Record totals in both resource accounts." ++ regionalAmount ok credit,
    regionalAmount (ok && advancedAssessments e) p.assessmentExtended,regionalAmount ok (p.taxExtended+p.assessmentExtended),
    seek (ok && !valid) "Check prior draw and original uncollected credit." ++
      regionalRow valid "Draw up to board-designated cash including reserve. Amount now drawable." ++ regionalAmount valid draw ++
      regionalRow (valid && !bond) "Restore advanced cash to same uses and limits. Restored and newly spendable principal." ++
      regionalAmount (valid && !bond) repaid ++ regionalAmount (valid && !bond) (p.principalReceivedAfterDraw-repaid) ++
      regionalRow (valid && bond) "Use associated revenues to pay debt or replenish bond reserve." ++
      regionalAmount (valid && bond) (p.principalReceivedAfterDraw+p.relatedDelinquentPenalties),
    regionalRow active "Funding required by law. County may issue Government Code §54773 bonds payable from delinquent taxes, assessments and penalties."]⟩
theorem county_draw_bounded (p : AdvancedLevy) (h : p.previousAdvancesOutstanding ≤ p.uncollectedCredit) :
    drawAgainstCounty p + p.previousAdvancesOutstanding ≤ p.uncollectedCredit := by
  unfold drawAgainstCounty
  omega
def partiallyAdvancedRoll : AdvancedLevy :=
  ⟨advanceCounty false,true,250000,100000,200000,75000,500000,180000,145000,14500,false,
    (140000,140000),(135000,135000),145000,5000⟩

structure ReceivedLevy where
  election : AdvanceElection
  dateDefaulted : Date
  redemptionFeeCollected : Bool
  apportioned : Nat
  unapportionedTax : Nat
  unapportionedAssessment : Nat
  redemptionCharge : Nat
  delinquencyPenalty : Nat
  costs : Nat
  saleRedemptionPool : Nat
  canceledBySale : Nat
  canceledApportioned : Nat
  deriving Repr, ToJson, FromJson
def receivedLevyRows (src : String) (p : ReceivedLevy) : Plan RegionalEffect :=
  let e := p.election
  let ok := countyAdvances e && countyRollIncluded e && (!(src=="4708") || !e.delinquent2627)
  let unapp := p.unapportionedTax+p.unapportionedAssessment
  let allLevies := p.apportioned+unapp
  let split := ok && allLevies>0
  let part := fun (amount share : Nat) => (amount : Rat)*share/allLevies
  let r := regionalRow ok
  let a := regionalAmount ok
  let redirected := e.countyElectsRedirect && redirectionOpen e
  let reserve := regionalRow (ok && redirected) "County general fund by §4703 election." ++
    regionalRow (ok && !redirected) "Credit tax losses reserve."
  let fee := if p.redemptionFeeCollected then SaleProceeds.redeemFee p.dateDefaulted else some (0,0)
  let (state,county) := fee.getD (0,0)
  let total := allLevies+p.costs+p.delinquencyPenalty
  let rows := match src with
  | "4708" => [r "Record current collection on both accounts.",r "Levy funds under Chapter 1a." ++ a unapp,
    r "Apportioned resources." ++ a p.apportioned,r "County general fund." ++ a p.costs,reserve ++ a p.delinquencyPenalty,
    r "Secured receivables." ++ a total]
  | "4710" => [r "Redemption fee to state then county." ++ regionalAmount (ok && fee.isSome) state ++ regionalAmount (ok && fee.isSome) county ++
    seek (ok && fee.isNone) "Verify default date and §4656.5 fee.",
    r "Chapter 1c taxes and respective assessment funds including allocated charges." ++
      measured split (p.unapportionedTax+part p.redemptionCharge p.unapportionedTax) ++
      measured split (p.unapportionedAssessment+part p.redemptionCharge p.unapportionedAssessment),
    r "Apportioned resources." ++ a p.apportioned ++ reserve ++
      measured (ok && (split || p.redemptionCharge==0)) (p.delinquencyPenalty+part p.redemptionCharge p.apportioned) ++
      seek (ok && !split && p.redemptionCharge>0) "Supply levy proportions.",
    r "To restricted fund only." ++ a p.costs,r "Improve delinquency information.",r "Redemption systems.",
    r "Monthly §4108 settlements.",r "Collector tax collection.",r "Secured receivables total." ++
      regionalAmount (ok && fee.isSome) (total+p.redemptionCharge+state+county)]
  | _ => [r "General distribution under Chapter 1.3, except redemption taxes and assessments." ++ a p.saleRedemptionPool,
    seek (ok && !split) "Supply levies." ++ measured split (part p.saleRedemptionPool p.apportioned) ++
      measured split (part p.saleRedemptionPool unapp),
    r "Tax funds under Chapter 1.3 then assessment funds under §4710(a)." ++
      measured split (part p.saleRedemptionPool p.unapportionedTax) ++ measured split (part p.saleRedemptionPool p.unapportionedAssessment),
    reserve ++ measured split (part p.saleRedemptionPool p.apportioned),
    r "Canceled receivable then canceled apportioned resources borne by reserve." ++ a p.canceledBySale ++
      regionalAmount (ok && p.canceledApportioned≤p.canceledBySale) p.canceledApportioned ++
      seek (ok && p.canceledApportioned>p.canceledBySale) "Reconcile canceled resources."]
  ⟨src,rows⟩
def receiptCounty : ReceivedLevy :=
  ⟨advanceCounty true,⟨2024,7,1⟩,true,210000,60000,30000,60000,30000,2000,225000,75000,52500⟩

structure CountyDeficiency where
  election : AdvanceElection
  boardMembers : Nat
  votingResolution : Nat
  secured : Bool
  defaultDay : Date
  firstPaid : Date
  cured : Option Date
  due : Nat
  paid : Nat
  latePenalty : Bool
  acceptsFull : Bool
  deriving Repr, ToJson, FromJson
def deficiencyRows (src : String) (p : CountyDeficiency) : Plan RegionalEffect :=
  let adopted := p.votingResolution≤p.boardMembers && 2*p.votingResolution>p.boardMembers
  let e := p.election
  let limit := if p.secured then p.defaultDay else Procedure.months p.firstPaid 6
  let ok := adopted && countyAdvances {e with asOf := p.firstPaid} && paidByDate e.asOf (some p.firstPaid) &&
    paidByDate limit (some p.firstPaid)
  let short := p.due-p.paid
  let small := ok && short+(p.paid-p.due)≤2000
  let full := small && p.acceptsFull
  let deficit := ok && short>0 && !full
  let cured := paidByDate e.asOf p.cured && p.cured.any (withinProgram p.firstPaid limit)
  let expired := deficit && !cured && e.asOf.stamp>limit.stamp
  ⟨src,[regionalRow deficit "Hold in trust. Notify taxpayer immediately of shortfall." ++ regionalAmount deficit short,
    dueOn (deficit && p.secured) limit ++ regionalRow (expired && p.secured) "Return insufficient payment. Usual tax default." ++
      regionalAmount (expired && p.secured) p.paid,
    dueOn (deficit && !p.secured) limit ++ regionalRow (expired && !p.secured) "Credit unsecured roll." ++ regionalAmount (expired && !p.secured) p.paid,
    regionalAmount (deficit && cured && p.latePenalty) short,regionalRow (deficit || full) "Auditor adjusts roll, taxes and penalties.",
    regionalRow small "Collector may accept in full. Auditor or controller prescribes accounting." ++ regionalRow full "Accepted in full.",
    parcelTest adopted]⟩
def partialCountyPayment : CountyDeficiency :=
  ⟨advanceCounty true,5,3,false,⟨2026,7,1⟩,⟨2025,12,31⟩,some ⟨2026,6,30⟩,92001,90000,true,true⟩
end TaxLaw.StateProcedureLaw
