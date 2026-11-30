import TaxLaw.DisasterLossAgainstGains
import TaxLaw.CharityBaseAndCohorts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

deriving instance DecidableEq for Disaster.Instrument

inductive FinancialDepositAt where
  | bank | institution591 | protectedUnion | similarChartered | outside
  deriving Repr, DecidableEq, ToJson, FromJson

structure FinancialInsolvency where
  place : FinancialDepositAt
  facts : Disaster.Insolvency
  officer : Bool
  valueBps : Nat
  siblingOfOfficerOrOwner : Bool
  related267ToOfficerOrOwner : Bool
  elect : Bool
  revokedWithConsent : Bool := false
  deriving Repr, ToJson, FromJson

def institutionLoss (x : FinancialInsolvency) : Disaster.Insolvency :=
  {x.facts with
    bank581institution591insuredOrStateProtectedCreditUnionOrCharteredSupervisedSimilar := x.place != .outside
    onePercentOwnerOrOfficer := x.officer || x.valueBps≥100
    relativeListedOr267bOfSuchOwnerOrOfficer := x.siblingOfOfficerOrOwner || x.related267ToOfficerOrOwner}

def amountAtInstitution (x : FinancialInsolvency) :=
  if !x.elect || x.revokedWithConsent then Disaster.Classification.outside
  else Disaster.electDeposit (institutionLoss x)

def depositClauses165 (x : FinancialInsolvency) : List EstimateLine :=
  let d := institutionLoss x
  let claim := x.elect && !x.revokedWithConsent
  let amount := match amountAtInstitution x with
    | .ordinary n | .subject165h n => some n | _ => none
  let ordinary := d.seekOrdinaryInsteadOfCasualty
  let eligible := d.individual && !d.onePercentOwnerOrOfficer && !d.relativeListedOr267bOfSuchOwnerOrOfficer
  let use := fun b => baseLine (amount.isSome && b) (amount.getD 0)
  let reject := fun b => taxLine (claim && b) "Ineligible for this election."
  let institution := fun k => taxLine (x.place==k) "Qualified financial institution."
  [use true,baseLine (claim && d.insolvencyOrBankruptcyLossEstimableAtClose) d.totalEstimatedLossAtInstitution,
   taxLine (claim && d.insolvencyOrBankruptcyLossEstimableAtClose) "Estimated insolvency or bankruptcy loss.",
   use (!ordinary),taxLine eligible "Qualified individual.",reject (x.valueBps≥100),reject x.officer,
   reject x.siblingOfOfficerOrOwner,reject x.related267ToOfficerOrOwner,
   taxLine (x.place != .outside) "Qualified institution.",institution .bank,institution .institution591,
   institution .protectedUnion,institution .similarChartered,
   taxLine d.depositAccountOrWithdrawableRepurchasableShare "Qualified deposit.",
   use ordinary,reject (ordinary && d.anyFederalInsuranceOnThisDeposit),
   baseLine (ordinary && amount.isSome) (Disaster.maximumOrdinary d),
   use true,taxLine amount.isSome "Apply the election to all covered deposit losses this year.",
   taxLine (x.elect && x.revokedWithConsent) "Revoked by consent.",
   taxLine amount.isSome "Displace §166 for this loss.",
   taxLine true "Check the bank rule in §582.",taxLine true "Apply §271 to political loans.",
   taxLine true "See §1242 for SBIC stock.",taxLine true "See §1243 for SBIC securities.",
   taxLine true "Check small-business stock loss eligibility under §1244."]

structure ProofOfLoss165 where
  general : Disaster.General
  casino : DamageLaw.Wagers
  worthless : Disaster.Worthless
  personal : PersonalLossYear
  firstYear : Disaster.Election
  bearer : Disaster.RegistrationRule
  affectedHome : Disaster.Unsafe
  deposit : FinancialInsolvency
  deriving Repr, ToJson, FromJson

def beforePersonal165 (x : ProofOfLoss165) : List EstimateLine :=
  let u := x.general
  let y := x.personal.taxableYear
  let forYear := Disaster.lossYear u==y && (y==2025 || y==2026)
  let m := u.lossBasedOn1011-u.insuranceOrOtherRecovery
  let claimed := fun k => baseLine (forYear && u.purpose==k) m
  let person := forYear && u.individual && u.purpose != .otherPersonal
  let valid := person || (forYear && !u.individual)
  let wagers := DamageLaw.capGame (DamageLaw.usGaming y) x.casino
  let w := x.worthless
  let deemedYear := Disaster.deemedCapitalSale w
  let security := Disaster.security w.instrument
  let kind := fun a => taxLine (security && a) "Security under §165(g)."
  let aff := w.taxpayerDomesticCorporation && w.directOwnership1504a2 && Disaster.substantial w.allYears
  [baseLine valid m,baseLine valid u.lossBasedOn1011,baseLine person m,
   claimed .tradeBusiness,claimed .forProfit,claimed .personalCasualtyOrTheft,
   fractionLine true wagers.1 10,fractionLine (y≥2026) (9*(x.casino.loss+x.casino.otherwiseAllowedRelatedExpense)) 10,
   baseLine true x.casino.winnings,baseLine (y≥2018) x.casino.otherwiseAllowedRelatedExpense,
   numbers u.theftDiscoveredIn.isSome (Disaster.lossYear u),
   taxLine (valid && u.capitalSaleOrExchange) "Apply §§1211 and 1212.",
   quarterDate (deemedYear.isSome && w.taxYearLastDay.valid) w.taxYearLastDay,
   kind true,kind (w.instrument == .share),kind (w.instrument == .stockRight),kind (w.instrument == .debt true true),
   taxLine (security && aff) "Treat as a noncapital asset for this purpose.",
   taxLine w.directOwnership1504a2 "Direct §1504(a)(2) ownership.",
   taxLine (Disaster.substantial w.allYears) "Active receipts exceed 90 percent.",
   baseLine true w.allYears.gainsOnStockAndSecurities]

def earlyAndRegistered165 (x : ProofOfLoss165) : List EstimateLine :=
  let e := x.firstYear
  let claim := Disaster.earlier e
  let filed := numbers claim.isSome (e.disasterYear-1)
  let area := taxLine e.areaAndLossFromStaffordDisaster "Stafford Act disaster area."
  let b := x.bearer
  let (permit,grant,bar) := Disaster.registeredResult b
  let allow := fun a => taxLine (a && permit) "Regulations may authorize an exception."
  let h := x.affectedHome
  let ordered := h.determination≤h.order && Disaster.treatedAsDisaster h
  [filed,filed,baseLine claim.isSome (min e.loss e.uncompensatedAsOfClaim),
   taxLine e.areaAndLossFromStaffordDisaster "Federal loan or guarantee appraisal may be authorized.",area,area,area,
   taxLine bar "Disallow the bearer obligation loss." ++ taxLine grant "Apply the regulatory exception.",
   taxLine b.required163f2 "Registration required.",
   taxLine b.required163f2 "Use §163(f)(2).",taxLine b.registeredUnder163f "Registered form under §163(f).",
   allow true,allow b.foreignBusiness,allow b.registeredBrokerDealerOrdinarySaleToCustomers,
   allow b.prescribedReports,allow b.promptlySurrenderedForRegisteredReplacement,allow b.guardsAgainstOtherUSDelivery,
   taxLine ordered "Unsafe-home rule.",numbers ordered (h.order-h.determination),
   taxLine h.homeInStaffordAssistanceAreaUnsafeDueToDisaster "Unsafe in the eligible area.",
   taxLine ordered "Treat the disaster loss as a casualty for (h) and (i)."]

def reasons165 (x : ProofOfLoss165) :=
  beforePersonal165 x ++ personal165Lines x.personal ++ earlyAndRegistered165 x ++ depositClauses165 x.deposit

structure LossOfLoan where
  data : DamageLaw.GivenDebt
  madeOrAcquiredInBusiness : Bool
  worthlessInBusiness : Bool
  deriving Repr, ToJson, FromJson

def purposes166 (p : LossOfLoan) :=
  let e := {p.data.entry with businessWhenMadeAcquiredOrLost := p.madeOrAcquiredInBusiness || p.worthlessInBusiness}
  {p.data with entry := e}

def lossOfNote166 (p : LossOfLoan) : List EstimateLine :=
  let d := purposes166 p
  let r := DamageLaw.badLoan false d
  let e := d.entry
  let individual := !e.corporate
  let non := individual && !e.businessWhenMadeAcquiredOrLost
  let ordinary := r.1 == .ordinary
  [baseLine (ordinary && e.becameWhollyWorthless) r.2,
   baseLine (ordinary && !e.becameWhollyWorthless) r.2 ++
    missingEstimate (r.1 == .agencyApprovalRequired) "Confirm discretionary allowance of the amount charged off.",
   baseLine true e.validDebtWithBasis,taxLine true "Subsection (c) repealed.",baseLine individual r.2,
   taxLine non "No ordinary deduction.",baseLine (r.1 == .shortTermCapital) r.2,
   taxLine non "Nonbusiness debt.",taxLine p.madeOrAcquiredInBusiness "Business at inception.",
   taxLine p.worthlessInBusiness "Business at worthlessness.",
   taxLine (r.1 == .refer165g582) "Use §165(g) for covered securities.",
   taxLine (DebtCost.partyBan e.political) "§271 disallows this loan.",
   taxLine d.bank582a "Apply the bank securities rule in §582."]

def lossProof165 : ProofOfLoss165 :=
  let est : Disaster.Insolvency := ⟨true,true,true,true,false,false,false,4000,23000,false,true⟩
  ⟨⟨true,.forProfit,false,2026,none,11000,2500⟩,DamageLaw.winning,
   ⟨.share,true,true,true,⟨91,0,0,9,0⟩,⟨2026,12,31⟩⟩,
   stateAndMajor false,⟨true,true,2026,8000,7500⟩,
   ⟨true,false,false,false,false,false,false,true,true⟩,⟨true,true,800,920⟩,
   ⟨.bank,est,false,99,false,false,true,false⟩⟩

theorem election_and_one_percent :
    let q := lossProof165.deposit
    amountAtInstitution q = .ordinary 16000 ∧
    amountAtInstitution {q with valueBps := 100} = .outside := by decide +kernel

theorem general_loss_positions (p : ProofOfLoss165) :
    [(beforePersonal165 p).length,(personal165Lines p.personal).length,
       (earlyAndRegistered165 p).length,(depositClauses165 p.deposit).length] = [21,33,21,27] := by rfl

end TaxLaw.IncomeDeductionsLaw
