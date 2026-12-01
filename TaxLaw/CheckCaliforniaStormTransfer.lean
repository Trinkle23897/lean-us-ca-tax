import TaxLaw.CheckCaliforniaInstallmentAid

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck StateProcedureLaw

structure StormRevenue where
  county : DisasterCountyRecord
  regularSecuredRoll : Bool
  fiscalStart : Nat
  installmentNumber : Nat
  unpaidAt5PMApril101986 : Nat
  delinquentPortion : Nat
  secondInstallmentReceiptsFromApril10ThroughCertification : Nat
  /-- Common denominator and the numerators of the three delinquency rates. -/
  scale : Nat
  for1982 : Nat
  for1983 : Nat
  for1984 : Nat
  reportedToFinanceUnder182 : Bool
  controllerReceipt : Option Date
  nonworkingHolidays : List Date
  deriving Repr, ToJson, FromJson

structure StormCertificate where
  collectorReportDue : Date
  delinquentNetOfReceiptsCents : Int
  ratesForThreeYears : List (Nat × Nat)
  allocationNumeratorCentsAndDenominator : Option (Nat × Nat)
  controllerAllocationDue : Option Date
  deriving Repr, ToJson, DecidableEq

def stormAssistance (x : StormRevenue) : Nat × Nat :=
  let denom := 3*x.scale
  (x.unpaidAt5PMApril101986 * (denom - (x.for1982+x.for1983+x.for1984)),denom)

def lessAverageRate (x : StormRevenue) (amount : Nat × Nat) : Prop :=
  amount.2 = x.scale * 3 ∧
    amount.1 = x.unpaidAt5PMApril101986 * amount.2 -
      (x.unpaidAt5PMApril101986*x.for1982 + x.unpaidAt5PMApril101986*x.for1983 + x.unpaidAt5PMApril101986*x.for1984)

theorem stormAssistance_agrees (x : StormRevenue) (n : Nat × Nat) :
    stormAssistance x = n ↔ lessAverageRate x n := by
  cases n
  simp [stormAssistance,lessAverageRate,Nat.mul_sub_left_distrib,Nat.mul_add]
  grind

def stormRecord := "Three delinquency rates, unpaid, delinquent, recovered amounts and controller receipt calendar"

def stormTransferRun (x : StormRevenue) : Outcome StormCertificate :=
  let due := x.controllerReceipt.bind fun d => TraderRights.businessAfter d 10 x.nonworkingHolidays
  let data := x.scale > 0 && max x.for1982 (max x.for1983 x.for1984) ≤ x.scale &&
    x.delinquentPortion ≤ x.unpaidAt5PMApril101986 &&
    x.controllerReceipt.all (fun d => d.valid && due != none && x.reportedToFinanceUnder182)
  recordWhen (aidRegion .storms1986 x.county false && x.regularSecuredRoll && x.fiscalStart == 1985 &&
    x.installmentNumber == 2) data stormRecord
    ⟨⟨1986,5,31⟩, (x.delinquentPortion : Int) - x.secondInstallmentReceiptsFromApril10ThroughCertification,
      [x.for1982,x.for1983,x.for1984].map (fun n => (n,x.scale)),
      if x.reportedToFinanceUnder182 then some (stormAssistance x) else none, due⟩

def stormTransferLaw (x : StormRevenue) : Outcome StormCertificate → Prop :=
  let area := x.installmentNumber = 2 ∧ x.fiscalStart = 1985 ∧ x.regularSecuredRoll ∧
      entitledArea .storms1986 x.county false
  let data := x.scale ≠ 0 ∧ (∀ n ∈ [x.for1982,x.for1983,x.for1984], n ≤ x.scale) ∧
    x.unpaidAt5PMApril101986 ≥ x.delinquentPortion ∧
    ∀ d, x.controllerReceipt = some d → x.reportedToFinanceUnder182 ∧
      d.valid ∧ TraderRights.businessAfter d 10 x.nonworkingHolidays ≠ none
  recordLaw area data stormRecord fun r =>
    r.collectorReportDue = ⟨1986,5,31⟩ ∧
    r.delinquentNetOfReceiptsCents + x.secondInstallmentReceiptsFromApril10ThroughCertification = x.delinquentPortion ∧
    r.ratesForThreeYears = [(x.for1982,x.scale),(x.for1983,x.scale),(x.for1984,x.scale)] ∧
    (∀ n, r.allocationNumeratorCentsAndDenominator = some n ↔ x.reportedToFinanceUnder182 ∧ lessAverageRate x n) ∧
    ∀ d, r.controllerAllocationDue = some d ↔ ∃ t, x.controllerReceipt = some t ∧
       TraderRights.businessAfter t 10 x.nonworkingHolidays = some d

theorem stormTransfer_agrees (x : StormRevenue) (y : Outcome StormCertificate) :
    stormTransferRun x = y ↔ stormTransferLaw x y := by
  apply record_agrees
  · simp [aidRegion_agrees]; grind
  · cases x.controllerReceipt <;> simp <;> grind
  · rintro ⟨a,b,c,d,e⟩
    rw [StormCertificate.mk.injEq,option_iff_some _ d,option_iff_some _ e]
    simp only [←stormAssistance_agrees]
    cases x.controllerReceipt <;> cases x.reportedToFinanceUnder182 <;> simp <;> grind

def stormLedger : StormRevenue :=
  ⟨countyBenefitCase .storms1986,true,1985,2,20000,13000,1000,100,2,3,4,true,none,[]⟩

def stormPayments : Rule := rule stormTransferLaw stormTransferRun stormTransfer_agrees stormLedger

theorem statewide_assistance_uses_unpaid :
    stormTransferRun stormLedger =
      .ordinary ⟨⟨1986,5,31⟩,12000,[(2,100),(3,100),(4,100)],some (5820000,300),none⟩ ∧
    stormTransferRun {stormLedger with secondInstallmentReceiptsFromApril10ThroughCertification := 4000} =
      .ordinary ⟨⟨1986,5,31⟩,9000,[(2,100),(3,100),(4,100)],some (5820000,300),none⟩ ∧
    stormTransferRun {stormLedger with fiscalStart := 2025} = .outside := by decide +kernel

structure InterimTransfer where
  county : DisasterCountyRecord
  certifiedUnder : String
  countyCertificate : Date
  financeVerifiedOn : Option Date
  certifiedCents : Nat
  controllerReceived : Option Date
  nonworkingHolidays : List Date
  deriving Repr, ToJson, FromJson

def interimRecord (a : LocalRelief) (x : InterimTransfer) : GrantAllocation :=
  ⟨⟨x.county.disaster.county,0,[]⟩,x.certifiedUnder,x.countyCertificate,
    if a == .storms1986 then some x.countyCertificate else x.financeVerifiedOn,
    x.certifiedCents,x.controllerReceived,x.nonworkingHolidays⟩

def interimSection (a : LocalRelief) (x : InterimTransfer) : Bool :=
  match a with
  | .storms1986 => x.certifiedUnder == "182.5" && aidRegion a x.county true
  | .earthquake1989 => x.certifiedUnder == "197.2" && aidRegion a x.county false
  | .ordinary => (x.certifiedUnder == "194.2" && aidRegion a x.county false) ||
                 (x.certifiedUnder == "194.3" && aidRegion a x.county true)

def certifiedSource (a : LocalRelief) (x : InterimTransfer) : Prop :=
  (entitledArea a x.county true ∧
    ((a = .storms1986 ∧ x.certifiedUnder = "182.5") ∨ (a = .ordinary ∧ x.certifiedUnder = "194.3"))) ∨
  (entitledArea a x.county false ∧
    ((a = .earthquake1989 ∧ x.certifiedUnder = "197.2") ∨ (a = .ordinary ∧ x.certifiedUnder = "194.2")))

theorem certifiedSource_agrees (a : LocalRelief) (x : InterimTransfer) :
    interimSection a x = true ↔ certifiedSource a x := by
  cases a <;> simp [interimSection,certifiedSource,aidRegion_agrees] <;> grind

def interimRun (a : LocalRelief) (x : InterimTransfer) : Outcome FundTransfer :=
  let g := interimRecord a x
  let result := if a == .storms1986 then ⟨none,controllerDue g,some x.certifiedCents⟩
                else transferDates g true
  recordWhen (interimSection a x) (financeDates g) allocationData result

def interimLaw (a : LocalRelief) (x : InterimTransfer) : Outcome FundTransfer → Prop :=
  let g := interimRecord a x
  recordLaw (certifiedSource a x) (allocationChronology g) allocationData fun r =>
    (a = .storms1986 ∧ r.verifiedCentsToAllocate = some x.certifiedCents ∧ r.directorCertifyBy = none ∧
     (∀ d, r.controllerAllocateBy = some d ↔ ∃ t, x.controllerReceived = some t ∧
       TraderRights.businessAfter t 10 x.nonworkingHolidays = some d)) ∨
    (a ≠ .storms1986 ∧ transferObligations g true r)

theorem interim_agrees (a : LocalRelief) (x : InterimTransfer) (y : Outcome FundTransfer) :
    interimRun a x = y ↔ interimLaw a x y := by
  apply record_agrees (certifiedSource_agrees a x) (financeDates_agree (interimRecord a x))
  intro r
  by_cases h : a = .storms1986
  · cases r with
    | mk d b n =>
      simp [h,interimRecord,controllerDue]
      rw [option_iff_some _ b]
      cases x.controllerReceived <;> simp <;> grind
  · simp [h,transferDates_agree]

def cashAdvance (a : LocalRelief) : Rule :=
  let sample := filingExample a (a == .storms1986)
  let issued := reportDay a (a == .storms1986) sample.latestInstallmentDay
  let article := match a with | .storms1986 => "182.5" | .earthquake1989 => "197.2" | .ordinary => "194.2"
  rule (interimLaw a) (interimRun a) (interim_agrees a)
    ⟨sample.county,article,issued,some issued,75000,some (Statute.plusDays 2 issued),[]⟩

end TaxLaw.CheckCalifornia
