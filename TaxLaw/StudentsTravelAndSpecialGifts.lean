import TaxLaw.HistoricEasementsAndHouseholdGifts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Charity
open California (Date)

structure PupilSupport where
  usK12 : Bool := false
  fullTime : Bool := false
  writtenPlacementProgram234 : Bool := false
  relative152d2AthroughG : Bool := false
  dependentUnderModified152 : Bool := false
  reimbursedDuringYear : Bool := false
  maintenancePaid : Nat := 0
  householdDaysThisYearByMonth : List Nat := []
  deriving Repr,ToJson,FromJson

def boardAndStudy (x : PupilSupport) := hosted x.usK12 x.fullTime x.writtenPlacementProgram234
  (x.relative152d2AthroughG || x.dependentUnderModified152) x.reimbursedDuringYear
  x.maintenancePaid x.householdDaysThisYearByMonth

def hostedPupil (x : PupilSupport) : List EstimateLine :=
  let prog := x.writtenPlacementProgram234
  let a := prog && x.householdDaysThisYearByMonth.length ≤ 12 && x.householdDaysThisYearByMonth.all (·≤31)
  [taxUnless (a && x.fullTime && x.usK12) (x.relative152d2AthroughG || x.dependentUnderModified152) "Eligible pupil",
   taxLine prog "Written household placement",taxLine (x.fullTime && x.usK12) "US full-time twelfth grade or below",
   baseLine a (boardAndStudy x),baseLine a (50*(x.householdDaysThisYearByMonth.filter (· ≥ 15)).length),
   taxLine (prog && x.reimbursedDuringYear) "Deny for year's reimbursement",
   taxLine x.relative152d2AthroughG "Relative exclusion",taxLine prog "Exclusive maintenance rule"]

structure SpecialOutlays where
  miles : Nat := 0
  qualifyingTravelCents : Nat := 0
  significantPersonalElement : Bool := false
  seat : Option AnnualTaxLaw.Stadium := none
  recognizedCaptain : Bool := false
  activeSanctionedThisYear : Bool := false
  eligibleEquipment : Nat := 0
  supplies : Nat := 0
  distribution : Nat := 0
  otherReasonableNecessary : Nat := 0
  deriving Repr,ToJson,FromJson

def travelAndAdmission (s : SpecialOutlays) : List EstimateLine :=
  let price := s.seat.getD ⟨false,false,false,0,0⟩
  let uni := price.university170b1Aii3304f
  let right := price.receivesRightToPurchaseStadiumTickets
  let subject := uni && right
  let amount := (AnnualTaxLaw.universitySeat false price).join
  [installmentLine (!s.significantPersonalElement && s.miles>0) (14*s.miles),
   installmentLine (s.qualifyingTravelCents+s.miles>0) (travel (!s.significantPersonalElement) s.qualifyingTravelCents s.miles),
   taxLine false "Former subsection (k)",baseLine (subject && amount.isSome) (amount.getD 0),
   taxLine subject "Disallow athletic ticket-right payment",baseLine uni price.gross,
   taxLine uni "Section 170(b)(1)(A)(ii)",taxLine uni "Section 3304(f) institution",
   taxLine right "Ticket purchase right",baseLine subject price.ticketPrice ++ baseLine subject (price.gross-price.ticketPrice)]

def sanctionedSupport (x : YearOfCharity) (s : SpecialOutlays) : List EstimateLine :=
  let valid := !x.corporation && (x.year==2025 || x.year==2026) && s.recognizedCaptain && s.activeSanctionedThisYear
  let total := s.eligibleEquipment+s.supplies+s.distribution+s.otherReasonableNecessary
  let allowed := if x.year==2025 then subsistence true true total else min total 50000
  [baseLine valid allowed,baseLine valid total,taxLine valid "Reasonable and necessary eligible expenses",
   baseLine valid s.eligibleEquipment,baseLine valid s.supplies,baseLine valid s.distribution,
   taxLine s.activeSanctionedThisYear "Within statutory sanction",taxLine valid "Supply eligibility and expense substantiation"]

structure EarningsFromIP where
  notifiedAtGift : Bool := false
  doneeTaxYearEnd : Date := ⟨0,0,0⟩
  netIncomeDate : Date := ⟨0,0,0⟩
  legalExpiry : Date := ⟨0,0,0⟩
  netAllocable : Nat := 0
  reported6050L : Nat := 0
  annualIndex : Nat := 0
  reducedInitialDeduction : Nat := 0
  aggregatePriorPercentageAmounts : Nat := 0
  fullTaxYears : Bool := true
  deriving Repr,ToJson,FromJson

def donatedIP (y : YearOfCharity) (z : PropertyUse) (x : EarningsFromIP) : List EstimateLine :=
  let given := y.gift.date
  let ok := z.intellectualPropertyListed && y.gift.group != .otherPrivateFoundation
  let qualified := ok && x.notifiedAtGift
  let allocated := x.doneeTaxYearEnd.year==y.year && x.netIncomeDate.stamp≤x.doneeTaxYearEnd.stamp
  let valid := [given,x.doneeTaxYearEnd,x.netIncomeDate,x.legalExpiry].all (·.valid) &&
    given.stamp≤x.netIncomeDate.stamp && x.annualIndex==y.year+1-given.year && x.fullTaxYears
  let time := x.netIncomeDate.stamp < (ISO.afterMonths given 120).stamp
  let life := x.netIncomeDate.stamp≤x.legalExpiry.stamp
  let a := qualified && valid && allocated && time && life && x.annualIndex≤12
  let now := creditIP qualified a x.annualIndex x.netAllocable x.reported6050L
  let extra := extraIP x.reducedInitialDeduction x.aggregatePriorPercentageAmounts now
  [baseLine a now ++ missingEstimate (qualified && !valid) "Reconcile income and calendar-year index",
   baseLine a extra,baseLine qualified x.netAllocable,numbers (qualified && allocated) y.year,
   taxLine (qualified && !time) "Outside ten years",taxLine (qualified && !life) "Legal life ended",
   [clause a False (.rate (ipcTenths x.annualIndex) 10)],taxLine qualified "Qualified contribution",
   baseLine qualified x.reducedInitialDeduction,taxLine (ok && x.notifiedAtGift) "Timely notice of designation",
   taxLine ok "Qualified intellectual property",taxLine (a && extra>0) "Increase linked to same donee for percentage limits",
   baseLine a (min x.reported6050L x.netAllocable),taxLine (qualified && x.annualIndex>12) "Beyond twelfth year",
   taxLine qualified "Secretary may issue guidance",missingEstimate (qualified && !x.fullTaxYears) "Check short-year modification",
   taxLine qualified "Secretary may determine allocable income"]

structure FractionalInterest where
  tangibleInterest : Bool := false
  solelyDonor : Bool := false
  donorAndDoneeOnly : Bool := false
  authorizedProportionalGift : Bool := false
  first : Date := ⟨0,0,0⟩
  died : Option Date := none
  asOf : Date := ⟨0,0,0⟩
  allToDoneeOrEligibleSuccessor : Option Date := none
  substantialPossession : Bool := false
  relatedUse : Bool := false
  firstValue : Nat := 0
  currentValue : Nat := 0
  deducted : Nat := 0
  interest : Nat := 0
  deriving Repr,ToJson,FromJson

def fractionalRows (x : FractionalInterest) : List EstimateLine :=
  let a := x.tangibleInterest && x.first.valid && x.asOf.valid && x.first.stamp≤x.asOf.stamp &&
    x.died.all (fun d => d.valid && d.stamp≥x.first.stamp)
  let owns := x.solelyDonor || x.donorAndDoneeOnly || x.authorizedProportionalGift
  let last := deadline x.first x.died
  let ended := a && x.asOf.stamp > last
  let more := a && x.first.stamp < x.asOf.stamp
  let given := x.allToDoneeOrEligibleSuccessor.any (fun d => d.valid && x.first.stamp≤d.stamp && d.stamp≤last)
  let (back,interest,extra) := fractional ended given x.substantialPossession x.relatedUse x.deducted x.interest
  [taxUnless a owns "Disallow fragmented ownership",taxLine (a && x.solelyDonor) "Owned by donor",
   taxLine (a && x.donorAndDoneeOnly) "Owned by donor and donee",
   taxLine (a && x.authorizedProportionalGift) "Approved proportional exception",
   baseLine more (shareBase owns x.firstValue x.currentValue),baseLine more x.firstValue,baseLine more x.currentValue,
   baseLine ended back ++ baseLine ended interest,taxLine (ended && !given) "Remaining interests missed earlier deadline",
   quarterDate a (ISO.afterMonths x.first 120),quarterDate (a && x.died.isSome) (x.died.getD x.first),
   taxLine (ended && !(x.substantialPossession && x.relatedUse)) "Donee compliance failed",
   taxLine (a && x.substantialPossession) "Substantial physical possession",
   taxLine (a && x.relatedUse) "Related exempt use",baseLine ended extra,
   taxLine a "Apply fractional definitions",taxLine more "Later interest in same asset",quarterDate a x.first]

inductive GiftReference where
  | childCare | trust | commonFund | partner | nonresidentAlien | academy | stateAgency | commissary | tribal
  deriving DecidableEq,Repr,ToJson,FromJson

def giftReferences (referrals : List GiftReference) : List EstimateLine :=
  let read := fun k => taxLine (referrals.contains k)
  [read .childCare "Section 501(k)",read .trust "Section 642(c)",read .commonFund "Section 584",
   read .partner "Section 702",read .nonresidentAlien "Section 873",read .academy "10 USC 8473",
   read .stateAgency "State Department Basic Authorities Act section 25",read .commissary "18 USC 4043",
   read .tribal "Section 7871"]

theorem two_partial_months :
    boardAndStudy ⟨true,true,true,false,false,false,290,[15,14]⟩ = 50 ∧
    boardAndStudy ⟨true,true,true,false,false,true,290,[15,15]⟩ = 0 := by decide

end TaxLaw.IncomeDeductionsLaw
