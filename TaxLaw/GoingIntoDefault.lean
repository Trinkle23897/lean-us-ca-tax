import TaxLaw.AuctionOffer
namespace TaxLaw.DefaultSale
open SourceReading Procedure Merchants Lean
def june (year day : Nat) : Date := ⟨year,6,day⟩
def declaration (year : Nat) : Moment := ⟨⟨year,7,1⟩,1⟩
def includeDefault (remindersAndAnnual redemptionReturned : Bool) (yearsLate : Nat) :=
 !remindersAndAnnual || (redemptionReturned && yearsLate≥3)
def listDay (year : Nat) (countyMailedBeforeJune30 : Bool) : Date :=
 ⟨if countyMailedBeforeJune30 then year+1 else year,9,8⟩
theorem no_return (yearsLate : Nat) : includeDefault true false yearsLate=false := by
 simp [includeDefault]
def normalNews (countyNewspaper : Bool) (adRate : Nat) :=
 (if countyNewspaper then "Government Code 6063" else "three public postings", adRate)
def multipleNews (q : Bool × Bool × Nat) :=
 if q.1 then ("RTC 3381",q.2.2) else normalNews q.2.1 q.2.2
def publicationRecord (factsAndAffidavit : Bool) (filed day : Date) :=
 (factsAndAffidavit,day.stamp>(months filed 84).stamp)
def addressWindow (first send july : Date) :=
 send.stamp>first.stamp && noticeWindow 21 35 send july
def onRoll (unpaidRealty previous possessory errorKnown : Bool) :=
 unpaidRealty && !previous && !possessory && !errorKnown
def payJune (year close : Nat) (closed : List Date) (paid : Moment) :=
 (Returns.following (june year 30) closed).map (fun endDay =>
   paid.value≤(Secured.Moment.mk endDay close).value)
def bidderClaim (actual depositAmount : Nat) :=
 (actual-depositAmount,min actual depositAmount,depositAmount-actual)
theorem bidder_account (actual bond : Nat) :
 let (pay,applied,lost) := bidderClaim actual bond
 pay+applied=actual ∧ applied+lost=bond := by simp [bidderClaim]; omega
def announce : Article "CA:3351" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (unpaidNotPriorOrPossessory,remindersBoth,mostRecentBack,years,year) := q
    if unpaidNotPriorOrPossessory && includeDefault remindersBoth mostRecentBack years then some (june year 8) else none)⟩
def affidavit : Article "CA:3352" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (sworn,timeAndDefault,feesAndRight,saleUnlessPaidOrPlan,septemberListExceptPaid) := q
    sworn && timeAndDefault && feesAndRight && saleUnlessPaidOrPlan && septemberListExceptPaid)⟩
def postings : Article "CA:3353" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (newspaper,adRate) := q
    normalNews newspaper adRate)⟩
def saleList : Article "CA:3361" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Bool =>
    let (year,yearsLate,residential36924,applicableCommercial) := q
    if yearsLate≥5 || (yearsLate≥3 && (residential36924 || applicableCommercial)) then some (june year 8) else none)⟩
def powerNotice : Article "CA:3362" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (dated,elapsedSpecified,conditionalSale,julyMinute,termination,officer,delinquentFY,numberedDescription) := q
    dated && elapsedSpecified && conditionalSale && julyMinute && termination && officer && delinquentFY && numberedDescription)⟩
def salePublication : Article "CA:3363" :=
  ⟨onFacts multipleNews⟩
def saleProof : Article "CA:3364" :=
  ⟨onFacts (fun q : Bool × Date × Date =>
    let (affidavitAndTrueCopy,fileDate,today) := q
    publicationRecord affidavitAndTrueCopy fileDate today)⟩
def sendWindow : Article "CA:3365" :=
  ⟨onFacts (fun q : Nat × Date × Date × Bool × Bool × Bool =>
    let (year,first,registeredSent,lastAssesseeAddress,searchDone,bankruptcy) := q
    (addressWindow first registeredSent (declaration year).day && lastAssesseeAddress && searchDone,bankruptcy))⟩
def sameInformation : Article "CA:3366" :=
  ⟨onFacts (fun sameAsPublishedOrCopy : Bool => sameAsPublishedOrCopy)⟩
def longList : Article "CA:3371" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool × Nat =>
    let (year,countyMailed,bothLimitedList,latestUndeliverable,yearsLate) := q
    if includeDefault bothLimitedList latestUndeliverable yearsLate then some (listDay year countyMailed) else none)⟩
def description : Article "CA:3372" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (redeemed,sworn,rightsAndOfficial,nameDescriptionTotalAsOf) := q
    redeemed || (sworn && rightsAndOfficial && nameDescriptionTotalAsOf))⟩
def medium : Article "CA:3373" :=
  ⟨onFacts multipleNews⟩
def listingProof : Article "CA:3374" :=
  ⟨onFacts (fun q : Bool × Date × Date =>
    let (swornTrueCopyFiled,fileDate,today) := q
    publicationRecord swornTrueCopyFiled fileDate today)⟩
def postponedLoan : Article "CA:3375" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Date =>
    let (subjectPostponement,defaultAfterEntry,residenceTransferOrMailChanged,death,event) := q
    if subjectPostponement && (defaultAfterEntry || residenceTransferOrMailChanged || death) then some (California.Statute.plusDays 60 event) else none)⟩
def loanProceeds : Article "CA:3376" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat =>
    let (requestedUnderPerjury,reducedMinimum,totalMoney,controllerOwed,collectorOwed) := q
    (requestedUnderPerjury,false,if reducedMinimum then OwnerRedemption.allocated totalMoney controllerOwed (collectorOwed+controllerOwed) else some controllerOwed))⟩
def localPapers : Article "CA:3381" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (necessityByCompetentAuthority,weeklyOrBetter,general,twoSuccessiveWeeks,dividedProperly) := q
    necessityByCompetentAuthority && weeklyOrBetter && general && twoSuccessiveWeeks && dividedProperly)⟩
def uniformMeasure : Article "CA:3382" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (annualBoardContract,commonUnit) := q
    annualBoardContract && commonUnit)⟩
def publicationContract : Article "CA:3383" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (properPortion,requiredRelatedItems) := q
    properPortion && requiredRelatedItems)⟩
def mayOrder : Article "CA:3384" :=
  ⟨onFacts (fun ordered : Bool => (ordered,false,false))⟩
def mailer : Article "CA:3385" :=
  ⟨onFacts (fun ordered : Bool => if ordered then ["tax collector","publication contract"] else [])⟩
def defaultAt : Article "CA:3436" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool × Bool =>
    let (year,unpaidRealty,prior,possessory,errorKnown) := q
    if onRoll unpaidRealty prior possessory errorKnown then some (declaration year) else none)⟩
def penaltySavings : Article "CA:3437" :=
  ⟨onFacts (fun q : Nat × Nat × List Date × Moment =>
    let (year,close,daysClosed,paid) := q
    payJune year close daysClosed paid)⟩
def incorrect : Article "CA:3438" :=
  ⟨onFacts (fun discoveredBeforeNotToDefault : Bool => (discoveredBeforeNotToDefault,discoveredBeforeNotToDefault))⟩
def enterRoll : Article "CA:3439" :=
  ⟨onFacts (fun q : Bool × Date × Nat =>
    let (delinquentRoll,date,amount) := q
    (if delinquentRoll then "delinquent" else "secured","tax defaulted",date,amount))⟩
def impairment : Article "CA:3441" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (permanentTendencyOnDefault,damage) := q
    if permanentTendencyOnDefault then some ("misdemeanor",damage) else none)⟩
def giveList : Article "CA:3442" :=
  ⟨onFacts (fun date : Date => California.Statute.plusDays 30 date)⟩
def notifyAssessor : Article "CA:3443" :=
  ⟨onFacts (fun declarationDate : Date => ("declaration of default",declarationDate))⟩
def alternative : Article "CA:3443.5" :=
  ⟨onFacts (fun machinePrepared : Bool => if machinePrepared then some "may use reproduced roll" else none)⟩
def originalVoid : Article "CA:3444" :=
  ⟨onFacts (fun q : Bool × Nat × List Nat =>
    let (canceledOrVoid,original,otherwiseValidYears) := q
    if canceledOrVoid then (otherwiseValidYears.filter (·>original)).min? else some original)⟩
def formPayment : Article "CA:3451" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (authorized2502or25032or2504,collectorAccepts) := q
    authorized2502or25032or2504 && collectorAccepts)⟩
def negotiable : Article "CA:3452" :=
  ⟨onFacts (fun q : Date × Bool =>
    let (accepted,dulyPaid) := q
    if dulyPaid then some accepted else none)⟩
def dishonor : Article "CA:3455" :=
  ⟨onFacts (fun notPaidOnPresentation : Bool => (notPaidOnPresentation,notPaidOnPresentation,notPaidOnPresentation))⟩
def loss : Article "CA:3456" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Bool × Nat =>
    let (unpaidWhenDue,cost,posted,claimUnpaid,daysSinceNotice) := q
    if unpaidWhenDue then some (bidderClaim cost posted,claimUnpaid && daysSinceNotice>30,if claimUnpaid && daysSinceNotice>30 then 5 else 0) else none)⟩
end TaxLaw.DefaultSale
