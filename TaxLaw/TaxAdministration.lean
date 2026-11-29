import TaxLaw.TermRemainder
namespace TaxLaw.Examination
open SourceReading Procedure Merchants Lean
structure Interview where
  relatesToDeterminationOrCollection : Bool
  criminalOrOfficerIntegrityInquiry : Bool
  inPerson : Bool
  issuedByAdministrativeSummons : Bool
  clearRequestForPermittedConsultation : Bool
  advanceTaxpayerRequestWithOwnCostAndEquipment : Bool
  agencyGaveRecordingNoticeInAdvance : Bool
  copyRequestedWithReimbursement : Bool
  admittedRepresentativeWrittenPowerAndEligible : Bool
def interview (x : Interview) :=
   let record := x.inPerson && x.agencyGaveRecordingNoticeInAdvance
   (!x.issuedByAdministrativeSummons && x.clearRequestForPermittedConsultation,
    x.inPerson && x.advanceTaxpayerRequestWithOwnCostAndEquipment,record,
    record && x.copyRequestedWithReimbursement,
    x.inPerson && x.admittedRepresentativeWrittenPowerAndEligible && !x.issuedByAdministrativeSummons)
theorem interview_suspension (x : Interview) (k : x.clearRequestForPermittedConsultation) :
    (interview x).1 = !x.issuedByAdministrativeSummons := by simp [interview,k]
def clinic (atMostNominalFee eslProgram representsWithinOrdinaryLimit : Bool) (low total : Nat) :=
  atMostNominalFee && (eslProgram || (representsWithinOrdinaryLimit && total>0 && low≤total && low*10≥total*9))
def advancePeriod (m : Date) := m.valid && m.year==2021 && m.month≥7
theorem no_child_advance (d : Date) (h : d.year=2025) : advancePeriod d=false := by
   simp [advancePeriod,h]
def rounding : Article "US:7504" :=
  ⟨direct (fun q : Bool × Nat => q.1) (fun (_regulationApplies,cents) => rounded cents 100)⟩
def personalSale : Article "US:7505" :=
  ⟨direct (fun usPersonaltyForRevenueDebtOrSecurity : Bool => usPersonaltyForRevenueDebtOrSecurity)
    (fun _ => "Secretary may sell under regulations.")⟩
def realEstateSale : Article "US:7506" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (federalRealEstateSubA,publicSale,noticeDays) := q
    federalRealEstateSubA && publicSale && noticeDays ≥ 20)⟩
def insolventBank : Article "US:7507" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1 && !q.2.2)
    (fun (_coveredInsolventBankCeased,_taxWouldDiminishNeededAssets,_chapter21or23) =>
       "No assessment, collection or payment into Treasury under (a) while protected.")⟩
def postalExpense : Article "US:7509" :=
  ⟨onFacts (fun costAttributableToChapter21 : Nat => ("Statement to Treasury at least monthly",costAttributableToChapter21))⟩
def officialPurchase : Article "US:7510" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
   (fun (_specifiedDutyFreePrivilege,_taxableDomesticUSSupplies) => "Extend privilege by regulations.")⟩
def reproduction : Article "US:7513" :=
  ⟨onFacts (fun _ : Unit => "Processing and reproduction of films authorized. Require regulatory use and disclosure safeguards.")⟩
def treasurySeal : Article "US:7514" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (approvedSubstituteSealOnCertificateOrAttestation,federalRegisterMaterial) := q
    approvedSubstituteSealOnCertificateOrAttestation && !federalRegisterMaterial)⟩
def course : Article "US:7516" :=
  ⟨direct (fun q : Bool × Bool × Nat => q.1 && q.2.1)
    (fun (_eligibleGovernmentPersonnel,_writtenRequest,trainingAndAidsCosts) =>
      ("Optional admission. Maximum reasonable fee",trainingAndAidsCosts))⟩
def representation : Article "US:7521" :=
  ⟨direct (fun x : Interview => x.relatesToDeterminationOrCollection && !x.criminalOrOfficerIntegrityInquiry) interview⟩
def noticeBasis : Article "US:7522" :=
  ⟨direct (fun coveredNotice : Bool => coveredNotice)
     (fun _ => "Describe basis and amounts of tax, interest, additions and penalties. Inadequacy alone does not invalidate.")⟩
def budgetShares : Article "US:7523" :=
  ⟨direct (fun listed1040Instructions : Bool => listed1040Instructions)
    (fun _ => "Prominent pie charts of relative major outlay and income categories.")⟩
def litc : Article "US:7526" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (feeOK,eslProgram,representsWithinLimit,at250OrBelow,total) := q
    clinic feeOK eslProgram representsWithinLimit at250OrBelow total)⟩
def volunteerMatch : Article "US:7526A" :=
  ⟨direct (fun q : Bool × Nat × Nat => q.1)
   (fun (_qualifiedProgram,eligibleMatchExcludingOverhead,grantRequested) => decide (grantRequested ≤ eligibleMatchExcludingOverhead))⟩
def certifiedHealth : Article "US:7527" :=
  ⟨direct (fun q : Date × Bool × Nat => q.1.valid && q.1.year < 2022 && q.2.1)
    (fun (_month,_eligibleAndProgramCovered,applicableAnnualPayment) => (725*applicableAnnualPayment,1000))⟩
def advanceChild : Article "US:7527A" :=
  ⟨onFacts advancePeriod⟩
def letterFee : Article "US:7528" :=
  ⟨direct (fun q : Bool × Option Nat × Nat => q.1)
    (fun (_rulingOpinionDeterminationOrSimilar,exemptionOrReduced,ordinary) => exemptionOrReduced.getD ordinary)⟩
def identityNotice : Article "US:7529" :=
  ⟨direct (fun secretaryConcludesActualOrPossibleMisuse : Bool => secretaryConcludesActualOrPossibleMisuse)
    (fun _ => "Notify, instruct, offer protection promptly and notify on investigation status without jeopardizing investigation.")⟩
def puertoRicoMatch : Article "US:7530" :=
  ⟨direct (fun q : Nat × Bool × Nat × Nat => q.1 ≥ 2021 && q.2.1)
    (fun (year,_creditAndReportingConditions,matchAmount,eligibleEducation) =>
       matchAmount+(if year≤2025 then min 1000000 eligibleEducation else 0))⟩
end TaxLaw.Examination
