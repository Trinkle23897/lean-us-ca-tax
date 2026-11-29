import TaxLaw.YearOfLoanInterest
import TaxLaw.Whole
namespace TaxLaw.AnnualTaxLaw
open Lean
/-- Each issue denotes a local statutory effect. Numbers in field names
    identify external definitions. "No directive" leaves other provisions
    free to classify the amount. Dates denote actual calendar dates;
    the year of a period is the year in which it begins. -/
inductive Issue where
  | park
  | tsunami
  | scheduled
  | licensed
  | withholding
  | team
  | loanAgency
  | fee
  | companyFee
  | medicalRate
  | openSpace
  | easement
  | official
  | services
  | spouses
  | estateYear
  | changeYear
  | outboundTransfer
  | lifeExchange
  | redemption
  | livestock
  deriving Repr, DecidableEq

inductive Circumstances where
  | park (employer : Bool) (businessYear : Bool) (cashOut65088_1f : Bool)
  | tsunami (whenPaid : Nat) (cash : Bool) (reliefFor26Dec2004IndianOcean : Bool) (allowed17201 : Bool) (elected : Bool)
  | scheduled (paidOrIncurredInTrade : Bool) (scheduleIorII : Bool) (traffickingByTradeOrItsActivities : Bool) (federalBan : Bool) (conductingStateBan : Bool)
  | licensed (startYear : Nat) (tradeBusiness : Bool) (commercialDivision10 : Bool) (licenseeDivision10 : Bool)
  | withholding (employerOrPayee : Bool) (coveredRTC18662orUIC13020 : Bool) (deductedAndWithheld : Bool)
  | team (startYear : Nat) (ownsAllOrPartOfFranchise : Bool) (professional : Bool) (fineOrPenaltyPaidOrIncurred : Bool) (assessedByOwnLeague : Bool)
  | loanAgency (borrowerPaidCalHFA : Bool) (prescribed52514 : Bool)
  | fee (under9008 : Bool)
  | companyFee (under9008a : Bool)
  | medicalRate (startYear : Nat) (concerns213a : Bool)
  | openSpace (abandonment51061or51093 : Bool) (recoupment51142 : Bool)
  | easement (abandonmentForTermination51061or51093 : Bool) (recoupment51142 : Bool)
  | official (paymentToOfficialOrEmployee : Bool) (unlawfulIfUSLawAppliedToBoth : Bool)
  | services (paidForPersonalServices : Bool) (reportRequiredUIC13050orRTC18631 : Bool) (reportedByExtendedDeadline : Bool)
  | spouses (fileSeparate : Bool) (ftbDeterminesNecessaryToReflectIncome : Bool)
  | estateYear (estate : Bool) (changingPeriod : Bool) (priorUses : Nat)
  | changeYear (changes : Bool) (annualAdoptionUnder441g : Bool) (nonCalendar : Bool) (secretaryApproved : Bool)
  | outboundTransfer (section367a : Bool) (repealByTCJA14102 : Bool)
  | lifeExchange (section453Be : Bool) (amendment13512b1 : Bool)
  | redemption (familyWaiver302c2 : Bool) (extensionTriggered : Bool)
  | livestock (startYear : Nat) (saleOrExchangeDate : Nat) (concerns451g : Bool)
  deriving Repr, ToJson, FromJson

def Circumstances.issue : Circumstances → Issue
  | .park _ _ _ => .park
  | .tsunami _ _ _ _ _ => .tsunami
  | .scheduled _ _ _ _ _ => .scheduled
  | .licensed _ _ _ _ => .licensed
  | .withholding _ _ _ => .withholding
  | .team _ _ _ _ _ => .team
  | .loanAgency _ _ => .loanAgency
  | .fee _ => .fee
  | .companyFee _ => .companyFee
  | .medicalRate _ _ => .medicalRate
  | .openSpace _ _ => .openSpace
  | .easement _ _ => .easement
  | .official _ _ => .official
  | .services _ _ _ => .services
  | .spouses _ _ => .spouses
  | .estateYear _ _ _ => .estateYear
  | .changeYear _ _ _ _ => .changeYear
  | .outboundTransfer _ _ => .outboundTransfer
  | .lifeExchange _ _ => .lifeExchange
  | .redemption _ _ => .redemption
  | .livestock _ _ _ => .livestock

def Test : Circumstances → Prop
  | .park employer businessYear cashOut65088_1f => employer ∧ businessYear ∧ cashOut65088_1f
  | .tsunami whenPaid cash reliefFor26Dec2004IndianOcean allowed17201 _ => 20050101 ≤ whenPaid ∧ whenPaid ≤ 20050131 ∧ cash ∧ reliefFor26Dec2004IndianOcean ∧ allowed17201
  | .scheduled paidOrIncurredInTrade scheduleIorII traffickingByTradeOrItsActivities _ _ => paidOrIncurredInTrade ∧ scheduleIorII ∧ traffickingByTradeOrItsActivities
  | .licensed startYear tradeBusiness commercialDivision10 _ => 2020 ≤ startYear ∧ startYear < 2030 ∧ tradeBusiness ∧ commercialDivision10
  | .withholding employerOrPayee coveredRTC18662orUIC13020 deductedAndWithheld => employerOrPayee ∧ coveredRTC18662orUIC13020 ∧ deductedAndWithheld
  | .team startYear ownsAllOrPartOfFranchise professional fineOrPenaltyPaidOrIncurred _ => 2014 ≤ startYear ∧ ownsAllOrPartOfFranchise ∧ professional ∧ fineOrPenaltyPaidOrIncurred
  | .loanAgency borrowerPaidCalHFA prescribed52514 => borrowerPaidCalHFA ∧ prescribed52514
  | .fee under9008 => under9008
  | .companyFee under9008a => under9008a
  | .medicalRate _ concerns213a => concerns213a
  | .openSpace abandonment51061or51093 recoupment51142 => abandonment51061or51093 ∨ recoupment51142
  | .easement abandonmentForTermination51061or51093 recoupment51142 => abandonmentForTermination51061or51093 ∨ recoupment51142
  | .official paymentToOfficialOrEmployee unlawfulIfUSLawAppliedToBoth => paymentToOfficialOrEmployee ∧ unlawfulIfUSLawAppliedToBoth
  | .services paidForPersonalServices reportRequiredUIC13050orRTC18631 _ => paidForPersonalServices ∧ reportRequiredUIC13050orRTC18631
  | .spouses fileSeparate ftbDeterminesNecessaryToReflectIncome => fileSeparate ∧ ftbDeterminesNecessaryToReflectIncome
  | .estateYear estate changingPeriod _ => estate ∧ changingPeriod
  | .changeYear changes annualAdoptionUnder441g nonCalendar _ => changes ∨ (annualAdoptionUnder441g ∧ nonCalendar)
  | .outboundTransfer section367a repealByTCJA14102 => section367a ∧ repealByTCJA14102
  | .lifeExchange section453Be amendment13512b1 => section453Be ∧ amendment13512b1
  | .redemption familyWaiver302c2 extensionTriggered => familyWaiver302c2 ∧ extensionTriggered
  | .livestock _ saleOrExchangeDate concerns451g => 19961231 < saleOrExchangeDate ∧ concerns451g

def Override : Circumstances → Prop
  | .tsunami _ _ _ _ elected => ¬elected
  | .scheduled _ _ _ federalBan conductingStateBan => ¬(federalBan ∨ conductingStateBan)
  | .licensed _ _ _ licenseeDivision10 => ¬licenseeDivision10
  | .team _ _ _ _ assessedByOwnLeague => ¬assessedByOwnLeague
  | .medicalRate startYear _ => startYear ≥ 2021
  | .services _ _ reportedByExtendedDeadline => reportedByExtendedDeadline
  | .estateYear _ _ priorUses => priorUses ≠ 0
  | .changeYear _ _ _ secretaryApproved => secretaryApproved
  | .livestock startYear _ _ => 1998 ≤ startYear
  | _ => False

inductive Direction where
  | ordinary162 (amount : Nat)
  | noDirective
  | givenOn (date : Nat)
  | mayChooseDay (date : Nat)
  | denyExpenseAndCredit (amount : Nat)
  | remove280E (sunset : Nat)
  | denyExpense (amount : Nat)
  | interest163 (amount : Nat)
  | tax275a6 (amount : Nat)
  | replace1000bpWith750
  | additionalDenialBeyond162c1 (amount : Nat)
  | ftbMayDisallow (amount : Nat)
  | ftbMayAllocateGrossBetweenSpouses
  | waiveFTBApprovalOnce
  | taxYearChangeBlocked
  | approvalMetForChange
  | keepPriorActiveTradeException
  | excludeSmallLifeAmendment
  | extend19057And19371OneYear
  | includeFloodAndOtherWeather
  deriving DecidableEq, Repr, ToJson

def Issue.normal (n : Nat) : Issue → Direction
  | .park => .ordinary162 n
  | .tsunami => .givenOn 20041231
  | .scheduled => .denyExpenseAndCredit n
  | .licensed => .remove280E 20301201
  | .withholding => .denyExpense n
  | .team => .denyExpense n
  | .loanAgency => .interest163 n
  | .fee => .tax275a6 n
  | .companyFee => .denyExpense n
  | .medicalRate => .replace1000bpWith750
  | .openSpace => .denyExpense n
  | .easement => .denyExpense n
  | .official => .additionalDenialBeyond162c1 n
  | .services => .ftbMayDisallow n
  | .spouses => .ftbMayAllocateGrossBetweenSpouses
  | .estateYear => .waiveFTBApprovalOnce
  | .changeYear => .taxYearChangeBlocked
  | .outboundTransfer => .keepPriorActiveTradeException
  | .lifeExchange => .excludeSmallLifeAmendment
  | .redemption => .extend19057And19371OneYear
  | .livestock => .includeFloodAndOtherWeather

def Issue.special : Issue → Direction
  | .tsunami => .mayChooseDay 20041231
  | .changeYear => .approvalMetForChange
  | _ => .noDirective

instance (a : Circumstances) : Decidable (Test a) := by
  cases a <;> dsimp [Test] <;> infer_instance
instance (a : Circumstances) : Decidable (Override a) := by
  cases a <;> dsimp [Override] <;> infer_instance

structure Event where
  amount : Nat
  circumstances : Circumstances
  deriving Repr, ToJson, FromJson

def eligible (s : Issue) (e : Event) :=
    e.circumstances.issue = s ∧ Test e.circumstances

def determine (s : Issue) (e : Event) :=
  if e.circumstances.issue != s || !decide (Test e.circumstances) then Direction.noDirective
  else if decide (Override e.circumstances) then s.special else s.normal e.amount

def sanctioned (s : Issue) (e : Event) :=
  Rules.Clauses (eligible s e) (Override e.circumstances) .noDirective
     (s.normal e.amount) s.special

theorem statutory_triggers_and_overrides (s : Issue) (e : Event) (y : Direction) :
    some (determine s e) = some y ↔ sanctioned s e y := by
  unfold sanctioned determine eligible Rules.Clauses
  simp only [Option.some.injEq, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true',
             decide_eq_true_eq, decide_eq_false_iff_not]
  by_cases a : Override e.circumstances <;> simp [a] <;> grind

theorem explicit_discretion (e : Event) :
    determine .services e = .noDirective ∨ determine .services e = .ftbMayDisallow e.amount := by
  unfold determine
  split <;> simp [Issue.normal, Issue.special]; grind
end TaxLaw.AnnualTaxLaw
