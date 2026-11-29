import TaxLaw.WrongProperty
namespace TaxLaw.RollRepair
open SourceReading Procedure Merchants Lean
inductive Cancel where
 | duplicate | wrong | decreased4876 | nonexistent | publicOwnerAnnexedAfterLien
 | acquiredWithin5081 | excess469 | unsupported
 deriving DecidableEq
def annul (c : Cancel) (proved exemptionProcedure countyForCity cityOK collectedAfterFour initiated120 : Bool) :=
 proved && exemptionProcedure && c != .unsupported &&
    (c != .wrong || !countyForCity || cityOK) && (!collectedAfterFour || initiated120)
theorem city_veto (p e late fast : Bool) :
 annul .wrong p e true false late fast=false := by simp [annul]
def publicLand (a b c : Bool) := a || b || c
def exception (title interest possession : Bool) := title || interest || possession
def cancelLand (unpaidPublic signed proofNoTitle title interest possession : Bool) :=
 unpaidPublic && signed && proofNoTitle && !exception title interest possession
theorem no_cancel_in_possession (p s n t i : Bool) :
 cancelLand p s n t i true=false := by simp [cancelLand,exception]
def lieuSection (number : Nat) := number==16 || number==36
def describedEscheat (elapsedFive claimWithinAllowed soldWithin : Bool) (redemption : Nat) :=
 if soldWithin then ("cancel, credit proceeds to estate",if claimWithinAllowed then redemption else 0)
 else if claimWithinAllowed then ("collect on approval",0)
 else if elapsedFive then ("cancel if no claim",0)
 else ("do not pay for five years",0)
def compulsory : Article "CA:4986" :=
  ⟨onFacts (fun q : Cancel × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (ground,proved,exemptionProcedure,countyForCity,consentOrAuthorization,collectedAfterFour,timely120) := q
    annul ground proved exemptionProcedure countyForCity consentOrAuthorization collectedAfterFour timely120)⟩
def cityTax : Article "CA:4986.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (cityGround,countyCollected,cityOrder,attorneyWritten) := q
    if cityGround && attorneyWritten && (countyCollected || cityOrder) then some (if countyCollected then "county" else "city record custodian") else none)⟩
def publicForeclosure : Article "CA:4986.3" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (uncollected,proved,boardOrder,legalWritten,coveredBond,cityAcquiredAfterLien,foreclosed,entitledAndInLieuResolution) := q
    uncollected && proved && boardOrder && legalWritten && coveredBond && cityAcquiredAfterLien && (foreclosed || entitledAndInLieuResolution))⟩
def recommend : Article "CA:4986.4" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (welfareBoardDeed,petition,factsTrue) := q
    (welfareBoardDeed && petition,welfareBoardDeed && petition && factsTrue))⟩
def knownEscheat : Article "CA:4986.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat =>
    let (describedAfterLien,fiveYears,claimantAwardDuring,soldDuring,estimate) := q
    if describedAfterLien then some (describedEscheat fiveYears claimantAwardDuring soldDuring estimate) else none)⟩
def unknownEscheat : Article "CA:4986.6" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (notDescribedAfterLien,discoveredBeforeSale,noHigher,responsibleProbateFinished,administratorWroteUneconomic) := q
    (notDescribedAfterLien,notDescribedAfterLien && discoveredBeforeSale && noHigher && !responsibleProbateFinished && !administratorWroteUneconomic))⟩
def uneconomic : Article "CA:4986.8" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (recommended,smallRelativeToCost,canceled,improvementBond) := q
    (recommended && smallRelativeToCost,canceled && !improvementBond))⟩
def needsCompliance : Article "CA:4987" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (exempt,procedureMet) := q
    exempt && !procedureMet)⟩
def interplead : Article "CA:4988" :=
  ⟨onFacts (fun sameYearRealCountyClaims : List Nat => if sameYearRealCountyClaims.length≥2 then sameYearRealCountyClaims.max? else none)⟩
def again : Article "CA:4990" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (multipleSameAgencyYear,justChargesPaid,certified) := q
    multipleSameAgencyYear && justChargesPaid && certified)⟩
def quietLien : Article "CA:4990.3" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (canceled,defendantStateCountyCity) := q
    canceled && defendantStateCountyCity)⟩
def cancelDefault : Article "CA:4991" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (declared,auditor,paidBefore,legallyCanceled,invalidLaterError) := q
    declared && auditor && (paidBefore || legallyCanceled || invalidLaterError))⟩
def cancelPower : Article "CA:4992" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (declared,auditor,canceled4991,laterErrorVoids) := q
    declared && auditor && (canceled4991 || laterErrorVoids))⟩
def stateVoid : Article "CA:5011" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (provedState,duplicate,errorOrInvalid,nonexistentImprovement) := q
    provedState && (duplicate || errorOrInvalid || nonexistentImprovement))⟩
def enterBoard : Article "CA:5012" :=
  ⟨onFacts (fun q : Date × String =>
    let (day,reason) := q
    (day,reason))⟩
def sendNotice : Article "CA:5013" :=
  ⟨onFacts (fun situsAuditor : String => ("cancellation statement",situsAuditor))⟩
def countyRecords : Article "CA:5014" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (entered,filedPreservedPublic,necessaryChanges) := q
    entered && filedPreservedPublic && necessaryChanges)⟩
def stateLand : Article "CA:5026" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (commissionApplication,noPatentAndPublicCertified,no5029Exception,order) := q
    (commissionApplication && noPatentAndPublicCertified && no5029Exception,order))⟩
def deedUnaffected : Article "CA:5027" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (deededForTaxes,canceled) := q
    deededForTaxes && canceled)⟩
def includedAtAuction : Article "CA:5028" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (publicLandsStateAuction,lienAtSale,excluded) := q
    publicLandsStateAuction && lienAtSale && !excluded)⟩
def swamp : Article "CA:5029" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (taxDeedFiledController,swampAndOverflow) := q
    taxDeedFiledController || swampAndOverflow)⟩
def federalOrState : Article "CA:5061" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (usPossessory,unfinishedFederalPayment,stateNotFullyPaid) := q
    publicLand usPossessory unfinishedFederalPayment stateNotFullyPaid)⟩
def mandatory : Article "CA:5062" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (unpaidPublic,verifiedOwner,commissionOrRegisterNoTitle,obtained,retains,possessed) := q
    cancelLand unpaidPublic verifiedOwner commissionOrRegisterNoTitle obtained retains possessed)⟩
def postAssessment : Article "CA:5063" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (title,interest,possession) := q
    exception title interest possession)⟩
def continues : Article "CA:5064" :=
  ⟨onFacts (fun taxForPossession : Nat => (taxForPossession,false))⟩
def lieu : Article "CA:5071" :=
  ⟨onFacts (fun q : Bool × Date × Nat × Date =>
    let (petition,baseDay,sectionN,firstMeeting) := q
    if petition && baseDay.stamp>19090324 && lieuSection sectionN then some firstMeeting else none)⟩
def commissionProof : Article "CA:5072" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (certifiedBase,sectionN) := q
    certifiedBase && lieuSection sectionN)⟩
def report : Article "CA:5073" :=
  ⟨onFacts (fun liensCanceled : Bool => if liensCanceled then ["State Lands Commission","county auditor"] else [])⟩
end TaxLaw.RollRepair
