import TaxLaw.SalesRefund

namespace TaxLaw.Procedure
open Lean California

structure Agreement where
  dueOrFinalDay : Nat
  enteredInWriting : Option Nat
  taxpayerAndAgencyConsentToChange : Bool
  fullyComplies : Bool
  collectionInJeopardy : Bool
  mailedReasonsAndRightToAdministrativeReview : Option Nat
  fraud : Bool

structure InstallmentRight where
  authorityForDiscretionaryWrittenPlanCoveringTaxInterestPenalties : Bool
  mayMutuallyModify : Bool
  mayTerminateWithNotice : Bool
  voidAndFullBalanceDueDay : Option Nat
  mustProvideReviewWithoutStayOfCollection : Bool
  relievePenaltyUnder : Option String
  useDueDateRatherThanNoticeFinality : Bool

def agreement (penalty : String) (due : Bool) (p : Agreement) : InstallmentRight :=
  let signed := p.enteredInWriting.isSome
  let canEnd := signed && !p.fullyComplies && !p.collectionInJeopardy
  let timely := p.enteredInWriting.any (withinDays p.dueOrFinalDay 45)
  ⟨true,signed && p.taxpayerAndAgencyConsentToChange, canEnd,
    if canEnd then p.mailedReasonsAndRightToAdministrativeReview.map (·+15) else none,true,
    if timely && p.fullyComplies && !p.fraud then some penalty else none,due⟩

def installment (penalty : String) (due : Bool) := all (agreement penalty due)

theorem collection_danger (s : String) (mode : Bool) (p : Agreement) (risk : p.collectionInJeopardy) :
    (agreement s mode p).voidAndFullBalanceDueDay = none := by simp [agreement,risk]

theorem relief_day_45 (s : String) (day n : Nat) (h : n ≥ day) :
    (agreement s true ⟨day,some n,false,true,false,none,false⟩).relievePenaltyUnder = some s ↔
    n ≤ day+45 := by simp [agreement,withinDays,h]

structure AnnualStatement where
  agreementInEffectUnder : String
  beginning : Nat
  paid : Nat
  ending : Nat

def statement (sectionRef : String) (beginBy : Nat) : Rule AnnualStatement (Nat × Nat × Nat × Nat) :=
  whenTrue (fun a => a.agreementInEffectUnder == sectionRef)
    (fun a => (beginBy,a.beginning,a.paid,a.ending))

structure Levy where
  propertyLevied : Bool
  jeopardyFound : Bool
  unlawful : Bool
  compliantPlanForThisDebt : Option String
  anAgreementAllowsLevy : Bool
  facilitatesCollectionOrBestForBoth : Bool

structure ReturnProperty where
  returnPropertyOrSaleProceeds : Bool
  returnedPropertyAlsoSubjectTo : Option String

def rightToReturn (plan reimbursementSection : String) (x : Levy) : ReturnProperty :=
  let firstTwo := x.unlawful || (x.compliantPlanForThisDebt == some plan && !x.anAgreementAllowsLevy)
  ⟨firstTwo || x.facilitatesCollectionOrBestForBoth,if firstTwo then some reimbursementSection else none⟩

def undoLevy (plan reimbursementSection : String) : Rule Levy ReturnProperty :=
  ⟨(·.propertyLevied),(·.jeopardyFound),rightToReturn plan reimbursementSection,fun _ => ⟨false,none⟩⟩

def releaseCertificate : Rule (Bool × Bool) Bool :=
  -- All due according to agency records as of certificate paid, or
  -- secured to its satisfaction. This is permission to issue.
  all (fun t => t.1 || t.2)

def executionCosts : Rule (Nat × Nat × Nat) (Nat × String) :=
  all (fun t => (t.1+t.2.1+t.2.2,"Payer liable. Warrant or other collection remedies authorized"))

def advanceCosts : Rule Nat (Nat × String) :=
  all (fun comparableExecutionCost =>
    (comparableExecutionCost,"Agency may pay or advance sheriff or marshal, agency approves newspaper fees"))

def debtorWithheld : Rule (Bool × Bool × Nat × Nat) Nat :=
  -- Transfer during effective notice, recovery prevented solely
  -- thereby, property/debt value, indebtedness.
  whenTrue (fun t => t.1 && t.2.1) (fun t => min t.2.2.1 t.2.2.2)

structure Partial where
  costsPenaltiesAndInterest : Nat
  taxesDue : Nat
  payment : Nat
  supervisorsApprove : Bool
  collectorAccepts : Bool

def partialAmounts (x : Partial) :=
  (min x.costsPenaltiesAndInterest x.payment, x.payment-x.costsPenaltiesAndInterest,
    x.taxesDue+x.costsPenaltiesAndInterest-x.payment)

def partialAllowed : Rule Partial (Bool × Option (Nat × Nat × Nat)) :=
  whenTrue (fun x => x.payment < x.costsPenaltiesAndInterest+x.taxesDue)
    (fun x => (x.supervisorsApprove, if x.supervisorsApprove && x.collectorAccepts
      then some (partialAmounts x) else none))

theorem additions_first (x : Partial) :
    (partialAmounts x).1 + (partialAmounts x).2.1 = x.payment ∧
    (x.payment ≤ x.costsPenaltiesAndInterest → (partialAmounts x).2.1 = 0) := by
  simp only [partialAmounts]; omega

structure TimeExtension where
  agreedInWriting : Bool
  agreedDay : Nat
  newEndExclusive : Nat

def extendPeriod (expiry : Nat) (w : TimeExtension) :=
  if w.agreedInWriting && w.agreedDay < expiry then max expiry w.newEndExclusive else expiry

def writtenWaiver (noticeStatute : String) : Rule (Nat × List TimeExtension) (String × Nat) :=
  all (fun p => (noticeStatute,p.2.foldl extendPeriod p.1))

theorem no_late_extension (k : Nat) (w : TimeExtension) (old : k ≤ w.agreedDay) :
    extendPeriod k w = k := by simp [extendPeriod,Nat.not_lt.mpr old]

def quarterlyArrears : Rule (Date × Date × Nat) (Date × Date × Nat × String) :=
  all (fun t => (monthEndAfter (quarterEnd t.1) 1,t.2.1,t.2.2,
    "§6591.5 modified monthly rate or fraction on determination exclusive of penalties until paid"))

structure Netting where
  overpaid : Nat
  overInterest : Nat
  otherPeriodUnderpaid : Nat
  interestAndPenalties : Nat

def offsetPeriod (overInterest : Bool) (crossRefs : List String) : Rule Netting (Nat × List String) :=
  all (fun x => (min (x.overpaid + if overInterest then x.overInterest else 0)
    (x.otherPeriodUnderpaid+x.interestAndPenalties),crossRefs))

def fraudPenalty : Rule (Nat × Bool) Nat :=
  whenTrue (·.2) (fun t => (t.1+2)/4) -- any part due to fraud or intent to evade

def vehicleEvasion : Rule (Nat × Bool) Nat :=
  -- Tax on purchase price, registration of vehicle, vessel or
  -- aircraft out of state with specific tax-evasion purpose.
  whenTrue (·.2) (fun t => (t.1+1)/2)

def delinquentFraud : Rule (Bool × Nat) (Nat × Nat) :=
  -- Failure to file due to fraud or intent to evade. Penalty-free
  -- base. The §6511 10 percent is cumulative, not replaced.
  whenTrue (·.1) (fun t => (penaltyTen t.2,(t.2+2)/4))

structure NoReturn where
  failedForThesePeriods : Bool
  within6487 : Bool
  discontinued : Bool
  useRatherThanSales : Bool
  taxOrOtherStateAmountCentsOnAvailableInformation : Nat

structure Estimate where
  mustEstimateFromAvailableInformation : Bool
  grossReceiptsOtherwiseTotalTaxablePurchaseOrSalePrices : Bool
  penaltyCents : Nat
  mayIssueBeforeDueAfterDiscontinuance : Bool
  mayUseMultiplePeriodsAndDeterminations : Bool

def noReturn : Rule NoReturn Estimate :=
  whenTrue (fun x => x.failedForThesePeriods && x.within6487)
    (fun x => ⟨true,!x.useRatherThanSales,penaltyTen x.taxOrOtherStateAmountCentsOnAvailableInformation,
      x.discontinued,true⟩)

def estimatedNotice := whenTrue id (fun _ : Bool =>
  "Prompt written notice of estimate, determination and penalty using deficiency service")

def jeopardyAssessment : Rule (Bool × Nat) (Nat × String) :=
  -- Agency believes delay jeopardizes collection.
  whenTrue (·.1) (fun t => (t.2,"Determine at once, note jeopardy, payable immediately"))

structure Urgent where
  serviceDay : Nat
  timelyFullPayment : Bool
  petitionFiledDay : Option Nat
  necessarySecurityPostedDay : Option Nat

def urgentFinal (interestSection : String) : Rule Urgent (Option Nat × String) :=
  whenTrue (fun x => !x.timelyFullPayment) (fun x =>
    (if x.petitionFiledDay.any (withinDays x.serviceDay 10) then none else some (x.serviceDay+10),
      "Delinquency penalty and interest under §" ++ interestSection))

def quickPetition (saleUnder : String) : Rule Urgent (Bool × Bool × String) :=
  all (fun x => (x.petitionFiledDay.any (withinDays x.serviceDay 10),
    x.necessarySecurityPostedDay.any (withinDays x.serviceDay 10),saleUnder))

-- Other enforcement, proof and interpretation rules.
def attachment := whenTrue id (fun _ : Bool => "Court may issue writ under CCP Ch. 5 without §485.010 showing")
def representsState := whenTrue id (fun _ : Bool => "Agency may act for people of California in proceeding")
def employ := whenTrue id (fun _ : Bool => "May employ necessary accountants, auditors, investigators and expert or clerical assistance")
def regulations (nonRetroactive : Bool) := all (fun _ : Unit =>
  ("Must enforce. May prescribe, adopt and enforce regulations governing administration and enforcement",nonRetroactive))
def cumulative := all (fun _ : Unit => "Cumulative remedies. Taking one does not elect it to exclude others")
def applicationForm : Rule Bool Bool := all id -- uses prescribed, prepared and furnished form
def continuation := whenTrue id (fun _ : Bool => "Continue substantially same preexisting law on same subject")
def employee : Rule Bool (Option String) :=
  overridden id (fun _ => some "Labor Code art. 1.5 beginning at §2775") (fun _ => none)
def territory : Rule (Bool × Bool) Bool := all (·.1) -- inside exterior limits, federal land or otherwise
def feeCollection (healthRef agency : String) : Rule String String :=
  whenTrue (· == healthRef) (fun _ => agency ++ " must administer and collect under this part")
def prosecution (discovery : Bool) : Rule (Date × Option Date) Date :=
  all (fun t => later (months t.1 36) (if discovery then t.2.map (months · 24) else none))
def primaFacie := whenTrue id (fun _ : Bool =>
  "Agency delinquency certificate is prima facie evidence of determination, delinquency and compliance in computing it")
def felony := whenTrue id (fun _ : Bool => "Felony for willful evasion, including attempt")
def suspendLicense (underRules : List String) : Rule (String × Option Nat × Nat) Bool :=
  whenTrue (fun t => underRules.contains t.1)
    (fun t => !t.2.1.any (fun properPreliminaryMailDay => properPreliminaryMailDay + 60 ≤ t.2.2))

end TaxLaw.Procedure
