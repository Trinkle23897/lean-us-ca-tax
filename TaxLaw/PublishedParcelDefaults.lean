import TaxLaw.PowerToSell

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure DefaultBulletin where
  property : SaleAuthority
  year : Nat
  possessoryInterest : Bool
  alreadyDefaulted : Bool
  redemptionCompleted : Bool
  taxesAssessmentsChargesPaid : Option Secured.Moment
  businessCloseMinute : Nat
  legalHolidays : List Date
  delinquentYears : Nat
  mailedDelinquenciesBeforeJune30 : Bool
  reminderBeforeYearEndAndAnnualRedemptionNotice : Bool
  latestReminderOrRedemptionUndeliverable : Bool
  assessmentsInOrder : List Nat
  deriving Repr, ToJson, FromJson
def reminderFilter (p : DefaultBulletin) :=
  DefaultSale.includeDefault p.reminderBeforeYearEndAndAnnualRedemptionNotice
    p.latestReminderOrRedemptionUndeliverable p.delinquentYears
def juneDelinquency (p : DefaultBulletin) : Option Bool := do
  let d := DefaultSale.june p.year 30
  guard (d.valid && p.businessCloseMinute < 1440 && p.legalHolidays.all Date.valid &&
    p.taxesAssessmentsChargesPaid.all momentOk)
  let day ← Returns.following d p.legalHolidays
  let paid := p.taxesAssessmentsChargesPaid.any (fun t => t.value ≤ (Secured.Moment.mk day p.businessCloseMinute).value)
  return !paid && !p.alreadyDefaulted && !p.possessoryInterest
def ascendingAssessments : List Nat → Bool
  | a::b::xs => a < b && ascendingAssessments (b::xs)
  | _ => true
def defaultBulletinRows (src : String) (p : DefaultBulletin) : Plan RegionalEffect :=
  let x := p.property
  let july := Date.mk p.year 7 1
  let q := saleFactsOn x july
  let filterByMail := reminderFilter p
  let unpaid := juneDelinquency p
  let start := unpaid == some true && filterByMail
  let listed := !p.redemptionCompleted && !p.possessoryInterest && (p.alreadyDefaulted || unpaid == some true) && filterByMail
  let defaultYear := if p.alreadyDefaulted then q.defaulted.year else p.year
  let september := DefaultSale.listDay defaultYear p.mailedDelinquenciesBeforeJune30
  let old := DefaultSale.oldEnough q 5
  let can := !p.redemptionCompleted && !p.possessoryInterest && p.alreadyDefaulted && ordinaryMaySell q
  let five := can && old
  let short := can && DefaultSale.commercial q && !q.ordinanceFiveYears
  let house := p.alreadyDefaulted && !p.redemptionCompleted && fastMaySell q && q.housingRequest.any DefaultSale.housing
  let power := five || short || house
  let june := DefaultSale.june p.year 8
  let row := regionalRow
  let showDefault := row start
  let showList := row listed
  let showPower := row power
  let remedy := "State right to redeem with penalties and fees, or by installments."
  let threshold := "Explain three-year commercial default."
  let requested := "State three-year default and §3692.4 low-income housing request."
  let address := "Identify redemption official."
  let rows := match src with
  | "3351" => [showDefault "Publish impending default." ++ dueOn start june ++
      seek unpaid.isNone "Check payments and June closing day.",parcelTest filterByMail]
  | "3352" => [showDefault "Use affidavit.",showDefault "State amount defaults unless paid.",
      showDefault "State time of default by operation of law. June payment through close of business." ++
      dueOn start ((Returns.following (DefaultSale.june p.year 30) p.legalHolidays).getD june),
      showDefault remedy,showDefault "State sale follows unless redeemed or on a maintained plan.",
      showDefault "Announce detailed listing by September 8 unless redeemed sooner." ++ dueOn start september]
  | "3371" => [showList "Publish default affidavit and list." ++ dueOn listed september,parcelTest filterByMail]
  | "3372" => [showList "Contents of published delinquent list.",showList "Affidavit of default.",
    showList remedy,showList address,showList "List each assessment.",
    showList "Name once if multiple values. Current assessee permitted.",showList "Describe property.",
    regionalAmount listed x.amountToRedeemAtPublication,row p.redemptionCompleted "Redeemed property may be omitted."]
  | "3361" => [showPower "Publish power and intent to sell." ++ dueOn power june,parcelTest five,parcelTest house,parcelTest short]
  | _ => [showPower "Include statutory particulars.",showPower "Notice date.",
    row five "At least five years of default July 1.",row short threshold,row house requested,
    showPower "Sale unless earlier redemption or installment plan.",showPower "Power if still defaulted at 12:01 a.m. July 1.",
    showPower "Right terminates if sold.",showPower address,showPower "State levy fiscal year.",
    showPower "Describe property. Number assessments in ascending order." ++
      seek (power && (p.assessmentsInOrder.isEmpty || !ascendingAssessments p.assessmentsInOrder)) "Correct assessment list.",
    regionalAmount power x.amountToRedeemAtPublication,showPower "Current roll assessee.",
    row (power && x.streetAddressOnRoll) "Show recorded street address."]
  ⟨src,rows⟩
def publishedDefault (already : Bool) : DefaultBulletin :=
  ⟨acceleratedParcel,2025,false,already,false,none,1020,[],if already then 4 else 1,true,already,true,[48,52,53]⟩
theorem reminder_requires_both_years_and_return :
    reminderFilter (publishedDefault true) ∧
    reminderFilter {(publishedDefault true) with delinquentYears := 2} = false ∧
    reminderFilter {(publishedDefault true) with latestReminderOrRedemptionUndeliverable := false} = false := by decide +kernel

structure CountyAdvertising where
  charterCounty : Bool
  collectorDeterminedLocalNecessity : Bool
  boardDeterminedLocalNecessity : Bool
  authorizedDistrictOrCombinationMostLikelyToNotify : Bool
  countyGeneralPaper : Bool
  authorizedLocalOrOnePaperPublishedInBoth : Bool
  seatPaperExists : Bool
  districtPaperExists : Bool
  seatPublication : Bool
  districtPublication : Bool
  postedCountyPlaces : Nat
  postedSeatPlaces : Nat
  generalWeeklyPublishedConsecutiveWeeks : Nat
  standard6063Compliant : Bool
  commonDenominator : Bool
  paidRate : Nat
  otherCountyAdvertisingRate : Nat
  firstPublication : Date
  sale : Date
  orderedMailing : Bool
  deriving Repr, ToJson, FromJson
def localNoticeRequired (x : CountyAdvertising) :=
  if x.charterCounty then x.boardDeterminedLocalNecessity else x.collectorDeterminedLocalNecessity
def auctionPublicized (x : CountyAdvertising) :=
  let press := x.generalWeeklyPublishedConsecutiveWeeks ≥ 3
  let post := x.postedSeatPlaces ≥ 3
  let seat := if x.seatPaperExists then press && x.seatPublication else post
  let district := if x.districtPaperExists then press && x.districtPublication else post
  x.sale.valid && x.firstPublication.valid && civilDay x.firstPublication + 21 ≤ civilDay x.sale &&
    ((press && x.authorizedLocalOrOnePaperPublishedInBoth) || (seat && district))
def advertisingRows (src : String) (x : CountyAdvertising) : Plan RegionalEffect :=
  let chosen := localNoticeRequired x
  let localPress := chosen && x.authorizedDistrictOrCombinationMostLikelyToNotify && x.generalWeeklyPublishedConsecutiveWeeks ≥ 2
  let standard := if x.countyGeneralPaper then x.standard6063Compliant else x.postedCountyPlaces ≥ 3
  let rows := match src with
  | "3381" => [regionalRow chosen "Publish locally on public interest, convenience and necessity finding.",
    regionalRow chosen "Divide by municipal, school, supervisor, notice or tax districts, map books, tax code areas or combinations." ++
      parcelTest x.authorizedDistrictOrCombinationMostLikelyToNotify,
    regionalRow chosen "Otherwise follow Article 1.7.",parcelTest localPress]
  | "3382" => [regionalRow true "Board annually contracts and sets rates.",
    regionalRow true "Common units required. Circulation graduation permitted." ++ parcelTest x.commonDenominator]
  | "3385" => [parcelTest x.orderedMailing,regionalRow x.orderedMailing "May authorize collector to mail.",
    regionalRow x.orderedMailing "May provide for mailing through publication contracts."]
  | "3702" => [regionalRow (auctionPublicized x) "Intended sale publication requirements met." ++
      seek (!auctionPublicized x) "Verify three weeks, location or postings and 21-day start.",
    regionalRow true "Apply Government Code §6080 ff. to public notice districts."]
  | _ => [parcelTest (if chosen then localPress else standard) ++
    regionalRow (!chosen && !x.countyGeneralPaper) "Post in three public county places.",
    parcelTest (x.paidRate ≤ x.otherCountyAdvertisingRate) ++ regionalAmount true x.otherCountyAdvertisingRate]
  ⟨src,rows⟩
def publishedAuction : CountyAdvertising :=
  ⟨true,false,true,true,true,true,true,true,false,false,0,0,3,true,true,2200,2300,⟨2025,7,15⟩,⟨2025,8,5⟩,true⟩
theorem twenty_one_day_publication :
    auctionPublicized publishedAuction ∧ auctionPublicized {publishedAuction with firstPublication := ⟨2025,7,16⟩} = false := by
  decide +kernel
end TaxLaw.StateProcedureLaw
