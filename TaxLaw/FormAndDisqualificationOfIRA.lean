import TaxLaw.QualificationThroughCoverage
import TaxLaw.IndividualIRA

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
inductive IndividualTrustee
  | section581 | insuredUnion | supervisedCorporation | approved | other
  deriving BEq, Repr, FromJson, ToJson

inductive InvestmentInCollectible
  | art | rugOrAntique | metalOrGem | preciousBullion | stampOrCoin
  | alcohol | designatedTangible | gold5112a | silver5112e | platinum5112k | stateCoin | other
  deriving BEq, Repr, ToJson, FromJson

structure TermsOfIRA where
  insurerAnnuity : Bool := false
  custodial : Bool := false
  trustee : IndividualTrustee := .section581
  writtenDomesticExclusiveBenefit : Bool := true
  groupAccount : Bool := false
  separatePerPerson : Bool := true
  separateRoth : Bool := true
  nontransferable : Bool := true
  variablePremium : Bool := true
  refundsAppliedByNextYearEnd : Bool := true
  cashOnlyExceptRollovers : Bool := true
  annualLimitUnderInstrument : Nat := 7000
  ageAtYearEnd : Nat := 40
  simplifiedPension : Bool := false
  simpleLimit : Option Nat := none
  noLifePolicies : Bool := true
  vested : Bool := true
  onlyPermittedPooling : Bool := true
  minimumDistributions : Bool := true
  prohibitedTransaction4975 : Bool := false
  borrowedUnderContract : Bool := false
  firstDayFMV : Nat := 0
  pledged : Nat := 0
  endowment : Nat := 0
  insuranceElement : Nat := 0
  investment : InvestmentInCollectible := .other
  acquisitionCost : Nat := 0
  meetsFuturesFineness : Bool := false
  physicallyHeldByTrustee : Bool := false
  deriving Repr, FromJson, ToJson

open TaxCode.Individual in
def ordinaryDepositLimit (age : Nat) := (A.iraDollarLimit age).toNat
def acceptanceLimit (x : TermsOfIRA) :=
  x.simpleLimit.getD (ordinaryDepositLimit x.ageAtYearEnd + if x.simplifiedPension then 70000 else 0)

def qualifiesIRA (x : TermsOfIRA) :=
  x.vested && x.minimumDistributions && x.annualLimitUnderInstrument ≤ acceptanceLimit x &&
    if x.insurerAnnuity then
      x.nontransferable && x.variablePremium && x.refundsAppliedByNextYearEnd && !x.borrowedUnderContract
    else x.writtenDomesticExclusiveBenefit && x.trustee != .other && x.cashOnlyExceptRollovers &&
      x.noLifePolicies && x.onlyPermittedPooling && !x.prohibitedTransaction4975 &&
      (!x.groupAccount || (x.separatePerPerson && x.separateRoth))

def permittedCoin (k : InvestmentInCollectible) :=
  [InvestmentInCollectible.gold5112a,.silver5112e,.platinum5112k,.stateCoin].contains k

def permittedBullion (x : TermsOfIRA) :=
  x.investment == .preciousBullion && x.meetsFuturesFineness &&
    x.physicallyHeldByTrustee && x.trustee != .other

def collectibleDistribution (x : TermsOfIRA) :=
  if x.investment == .other || permittedCoin x.investment || permittedBullion x then 0 else x.acquisitionCost

def individualAccountRows (x : TermsOfIRA) : List Finding :=
  let ann := x.insurerAnnuity
  let trust := !ann
  let trustee := x.trustee != .other
  let limit := acceptanceLimit x
  let valid := qualifiesIRA x
  let group := trust && x.groupAccount
  [instructionIf (trust && valid) "Treat this written domestic exclusive-benefit trust as an IRA.",
   amountIf trust limit ++ instructionIf trust "Accept only cash and respect the annual cap except for qualified rollovers.",
   instructionIf (trust && trustee) "Use a bank or approved trustee.",
   instructionIf (trust && x.noLifePolicies) "Prohibit life insurance investment.",
   instructionIf (trust && x.vested) "Require a nonforfeitable account.",
   instructionIf (trust && x.onlyPermittedPooling) "Commingle only through common trust or investment funds.",
   instructionIf (trust && x.minimumDistributions) "Apply required distributions and incidental death rules as modified for Roth.",
   instructionIf (ann && valid) "Treat the insurer's annuity or endowment as an individual retirement annuity.",
   instructionIf (ann && x.nontransferable) "Bar transfer by the owner.",
   instructionIf ann "Apply premium requirements separately.",
   instructionIf (ann && x.variablePremium) "Require unfixed premiums.",
   amountIf ann limit,
   instructionIf (ann && x.refundsAppliedByNextYearEnd) "Apply refunds to future premiums or additional benefits by the following year end.",
   instructionIf (ann && x.minimumDistributions) "Apply distribution and incidental death requirements as modified for Roth.",
   instructionIf (ann && x.vested) "Require nonforfeitable owner interest.",
   instructionIf (ann && x.borrowedUnderContract) "Disqualify on business-year opening under section 408(e)(3).",
   instructionIf group "Permit a domestic employee or association trust created exclusively for employees, members or beneficiaries.",
   instructionIf (group && valid) "Require the ordinary IRA safeguards.",
   instructionIf (group && x.separatePerPerson) "Segregate interests of workers, members and spouses.",
   instructionIf (group && x.separateRoth) "Account separately for Roth assets.",
   instructionIf group "Permit investment in a shared fund."]

def lostAccountStatusRows (x : TermsOfIRA) : List Finding :=
  let rule := instructionIf true
  let trust := !x.insurerAnnuity
  let violation := trust && x.prohibitedTransaction4975
  let endow := trust && x.endowment > 0 && x.insuranceElement ≤ x.endowment
  [instructionIf (trust && qualifiesIRA x) "Exempt the account except for section 511 business income tax.",
   instructionIf violation "Cease IRA treatment on the first day of the year of an owner or beneficiary prohibited transaction under section 4975.",
   instructionIf violation "Treat the beneficiary owner as account creator.",
   instructionIf violation "Use separate employee or association accounts.",
   instructionIf violation "Treat each IRA separately for disqualification.",
   amountIf violation x.firstDayFMV,
   amountIf (!trust && x.borrowedUnderContract) x.firstDayFMV ++ instructionIf (!trust && x.borrowedUnderContract) "End annuity treatment and include opening fair value.",
   amountIf (trust && !violation) x.pledged,
   instructionIf endow "Split eligible endowment purchases by purpose.",
   amountIf endow (x.endowment-x.insuranceElement) ++ instructionIf endow "Treat the savings portion as rollover.",
   amountIf endow x.insuranceElement ++ instructionIf endow "Treat insurance cost as distributed.",
   rule "Preserve common fund exemption on inclusion of qualified section 401(a) trust assets.",
   instructionIf false "Repealed.",
   rule "Disregard community property law.",
   instructionIf (x.custodial && qualifiesIRA x) "Treat this eligible custodial account as a trust and its custodian as trustee.",
   rule "Trustees and issuers report contributions, dates, distributions and other prescribed matters.",
   rule "File Treasury reports as prescribed.",
   rule "Furnish individual reports.",
   dateIf true ⟨2026,1,31⟩,
   rule "Use the prescribed reporting manner.",
   instructionIf x.simpleLimit.isSome "Require one annual Treasury report and a balance and activity statement to the owner within 31 days of year end.",
   amountIf x.simplifiedPension (acceptanceLimit x)]

def accountInvestmentRows (x : TermsOfIRA) : List Finding :=
  let rule := instructionIf true
  let k := x.investment
  let coin := permittedCoin k
  let exempt := coin || permittedBullion x
  [amountIf true (collectibleDistribution x) ++ instructionIf true "Recognize account cost as distributed from an IRA or individually directed 401(a) account.",
   rule "Identify covered tangible assets.",
   instructionIf (k == .art) "Include works of art.",
   instructionIf (k == .rugOrAntique) "Include rugs and antiques.",
   instructionIf (k == .metalOrGem || k == .preciousBullion) "Include metals and gems subject to bullion relief.",
   instructionIf (k == .stampOrCoin) "Include stamps and coins subject to listed coin exceptions.",
   instructionIf (k == .alcohol) "Include alcoholic beverages.",
   instructionIf (k == .designatedTangible) "Include Treasury-designated tangible personal property.",
   instructionIf exempt "Remove the statutory coin and bullion exceptions.",
   instructionIf coin "Exempt specifically authorized coins.",
   instructionIf (k == .gold5112a) "Include title 31 section 5112(a)(7)-(10) gold.",
   instructionIf (k == .silver5112e) "Include section 5112(e) silver.",
   instructionIf (k == .platinum5112k) "Include section 5112(k) platinum.",
   instructionIf (k == .stateCoin) "Include state-issued coins.",
   instructionIf (k == .preciousBullion && x.meetsFuturesFineness) "Gold, silver, platinum or palladium must meet regulated futures contract fineness.",
   instructionIf (exempt && k == .preciousBullion) "Require physical possession by a section 408(a) trustee for bullion.",
   rule "Classify banks for section 408(a)(2).",
   instructionIf (x.trustee == .section581) "Include section 581 banks.",
   instructionIf (x.trustee == .insuredUnion) "Include qualifying insured credit unions.",
   instructionIf (x.trustee == .supervisedCorporation) "Include state corporations examined and supervised by the banking regulator."]

def bullionInAccount (custody : Bool) : TermsOfIRA :=
  {investment := .preciousBullion, acquisitionCost := 7500,
    meetsFuturesFineness := true, physicallyHeldByTrustee := custody}

theorem custody_required_for_exempt_bullion :
    collectibleDistribution (bullionInAccount true) = 0 ∧
    collectibleDistribution (bullionInAccount false) = 7500 ∧
    collectibleDistribution {bullionInAccount false with investment := .gold5112a} = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
