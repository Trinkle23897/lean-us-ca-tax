import TaxLaw.StatusAndTaxes
import TaxLaw.RatesCombined
import TaxLaw.ChildInvestments

namespace TaxLaw.IncomeDeductionsLaw
open Lean Taxable CodeConstructionLaw
open TaxCode.Individual (Filing)
deriving instance Repr, ToJson, FromJson for Taxable.Parent, Taxable.ClassAmounts

inductive ScheduleSubject where
  | person (filing : Filing)
  | estate | trust
  deriving Repr, DecidableEq, ToJson, FromJson

def ScheduleSubject.status : ScheduleSubject → Option Filing
  | .person f => some f
  | _ => none

structure ChildAssessment where
  allocation : FamilyTax
  who : Parent
  creditsExclusionsAndDeductionsFixed : Bool
  parentUsesYearEndingInChildYearOrAuthorizedAlternative : Bool
  onlyDividendsAndInterest : Bool
  gross : Nat
  estimatedPaymentsOrBackupWithholding : Bool
  responsibleParentElects : Bool
  preference57a5 : Nat
  parentSection1TaxAfterIncomeShift : Option Nat
  deriving Repr, ToJson, FromJson

def obtainsElection (q : ChildAssessment) : Election :=
  ⟨q.allocation.child,q.onlyDividendsAndInterest,q.gross,
   q.estimatedPaymentsOrBackupWithholding,q.responsibleParentElects,q.preference57a5⟩

/-- Facts for one uniform tranche of dividends. A partly covered
    payment must be split at the related-payment boundary before use. -/
structure DividendReview where
  item : Taxable.Dividend
  usPossession : Bool
  qualifyingTreaty : Bool
  mutualSavings591 : Bool
  employerSecurity404k : Bool
  relatedPayments : Bool
  passThroughFund : Bool
  shareLoss : Nat
  aggregateExtraordinaryQualified : Nat
  deriving Repr, ToJson, FromJson

def dividendProofs (s : DividendReview) : Bool :=
  let p := s.item
  let h := p.holding
  p.company.usPossessionOrEligibleSatisfactoryTreatyWithInformationExchange ==
      (s.usPossession || s.qualifyingTreaty) &&
    p.relatedPaymentObligationOr591or404k == (s.relatedPayments || s.mutualSavings591 || s.employerSecurity404k) &&
    h.bought.valid && h.exDividend.valid2025 && h.soldOrHeldThrough.valid &&
    h.bought.stamp < h.exDividend.stamp && h.exDividend.stamp ≤ h.soldOrHeldThrough.stamp &&
    decide (h.riskReduced.map California.Date.stamp).Nodup && h.riskReduced.all California.Date.valid &&
    p.takenAsInvestmentIncome ≤ p.amount && p.eligibleAfter854and857 ≤ p.amount &&
    (s.passThroughFund || p.eligibleAfter854and857 == p.amount)

inductive ThroughEntity where
  | regulated | realEstate | sCorporation | partnership | estate | trust | commonTrust | electing1295
  deriving Repr, DecidableEq, ToJson, FromJson

structure GainsSource where
  amounts : ClassAmounts
  fromPassThrough : Option ThroughEntity
  entitySaleAttributableCollectibles : Nat
  allocated1231cOrdinary : Nat
  deriving Repr, ToJson, FromJson

structure FederalRateFacts where
  taxpayer : ScheduleSubject
  amounts : Gains
  childStudy : Option ChildAssessment
  sources : Option GainsSource
  dividends : Option (List DividendReview)
  incomeAndLegalClassificationConfirmed : Bool
  deriving Repr, ToJson, FromJson

def quantifiedGains (q : FederalRateFacts) :=
  q.incomeAndLegalClassificationConfirmed &&
  q.amounts.electedGainAsInvestmentIncome ≤ q.amounts.netCapitalWithoutDividends &&
  q.sources.all (fun src =>
    classes src.amounts == (q.amounts.rate28,q.amounts.unrecaptured1250) &&
    src.amounts.actualExclusion1202 ≤ src.amounts.exclusion1202WithoutPercentLimit &&
    src.amounts.from1231IncludedInPrevious ≤ src.amounts.depreciation1250As100PctNotAlreadyOrdinary &&
    src.entitySaleAttributableCollectibles ≤ src.amounts.directAndAttributedCollectiblesGains &&
    (src.entitySaleAttributableCollectibles == 0 || src.fromPassThrough == some .partnership ||
      src.fromPassThrough == some .sCorporation || src.fromPassThrough == some .trust)) &&
  q.dividends.all (fun ds => ds.all dividendProofs &&
    (ds.map (fun d => preferential d.item)).sum == q.amounts.qd)

def scheduleCents (q : FederalRateFacts) (n : Nat) : Nat :=
  match q.taxpayer.status with
  | some f => (TaxCode.Individual.C.scheduleCents f n).toNat
  | none => estateCents n

def effectiveCents (q : FederalRateFacts) : Nat :=
  match q.taxpayer.status with
  | some f => (rateReadings f q.amounts).1.toNat
  | none => estateRate q.amounts

theorem capital_limits_any_filer (q : FederalRateFacts) :
    effectiveCents q ≤ scheduleCents q q.amounts.taxable := by
  unfold scheduleCents effectiveCents
  cases q.taxpayer.status with
  | none => exact (estate_bounds _).1
  | some f =>
    dsimp only [rateReadings,TaxCode.Forms.ScheduleD.statuteTax,columns]
    split <;> omega

def numbers (ok : Bool) (n : Nat) : EstimateLine := [clause ok False (.count n)]
def standardClass (q : FederalRateFacts) := q.taxpayer.status.getD Filing.single

def bracketRows (q : FederalRateFacts) : List EstimateLine :=
  let ok := quantifiedGains q
  let person := q.taxpayer.status.isSome
  let f := standardClass q
  let couple := person && (f == .mfj || f == .qss)
  let ti := q.amounts.taxable
  let ordinary := scheduleCents q ti
  let year := (PersonalLaw.basePeriod 2025 12).getD 0
  let basis := (PriceIndex.relative year).getD (0,0)
  let chained := (PriceIndex.chained 2016).sum
  let urban := (PriceIndex.allUrban 2016).sum
  let quantum := if person && (f == .single || f == .mfs) then 25 else 50
  [baseLine (ok && couple) ti ++ missingEstimate (!ok) "Reconcile net gains, qualified dividends and the 2025 return.",
   taxLine (ok && person && f == .mfj) "Joint §6013 filer.",
   taxLine (ok && person && f == .qss) "Qualifying surviving spouse.",
   installmentLine (ok && couple) ordinary,
   installmentLine (ok && person && f == .hoh) ordinary,
   installmentLine (ok && person && f == .single) ordinary,
   installmentLine (ok && person && f == .mfs) ordinary,
   baseLine (ok && !person) ti,
   taxLine (ok && q.taxpayer == .estate) "Estate subject to §1(e).",
   taxLine (ok && q.taxpayer == .trust) "Trust subject to §1(e).",
   installmentLine (ok && !person) ordinary,
   quarterDate true ⟨2024,12,15⟩,
   taxLine true "Use the annually indexed replacement tables.",
   numbers true year,
   taxUnless true true "Base 1992 displaced by §1(j)(3).",
   taxUnless true true "Base 1993 displaced by §1(j)(3).",
   taxLine true "Retain the marginal percentages.",
   taxLine true "Recompute the amounts on completed brackets.",
   taxLine true "Determine the annual cost-of-living increase.",
   numbers true (basis.1-basis.2) ++ numbers true basis.2,
   numbers true (PriceIndex.chained 2024).sum,
   numbers true chained,
   numbers true chained ++ numbers true urban,
   numbers true chained,
   numbers true urban,
   numbers true basis.2,
   taxLine true "Take the twelve-month CPI average ending August 31.",
   taxLine true "Use the required all-urban-consumer CPI series.",
   taxLine true "Obtain C-CPI-U from BLS.",
   taxLine true "Use the vintage published when the August figure first becomes available.",
   taxLine true "Average the twelve observations ending August 31. Equal denominators cancel.",
   baseLine true quantum,
   baseLine (person && (f == .mfs || f == .single)) quantum,
   taxUnless true true "§1(j)(3)(B)(iii) displaces the 15% bracket rule.",
   taxUnless couple true "Prior twice-single 15% bracket.",
   taxUnless (person && f == .mfs) true "Prior half-joint 15% bracket."]

def zeroEnd (q : FederalRateFacts) :=
  match q.taxpayer.status with | some f => (TaxCode.Individual.C.maxZeroRate f).toNat | none => 3250
def fifteenEnd (q : FederalRateFacts) :=
  match q.taxpayer.status with | some f => (TaxCode.Individual.C.max15Rate f).toNat | none => 15900

/-- Positions 161–187 all belong to subsection (i), displaced in
    2025 by the express exception in (j)(1)(A). The 2025 CPI vintage
    and the prospective amendment have different starting years. -/
def replacementTables (q : FederalRateFacts) : List EstimateLine :=
  let f := standardClass q
  let person := q.taxpayer.status.isSome
  let couple := person && (f == .mfj || f == .qss)
  let single := person && f == .single
  let mfs := person && f == .mfs
  let head := person && f == .hoh
  let value := scheduleCents q q.amounts.taxable
  let ok := quantifiedGains q
  let z := zeroEnd q
  let full := fifteenEnd q
  List.replicate 27 (taxUnless true (!PersonalLaw.current .preTCJA_i)
    "Historical §1(i) rate change displaced by §1(j)(1)(A).") ++
  [taxLine true "2025 falls in the §1(j) period.",
   taxLine true "Disapply subsection (i).",
   taxLine true "Substitute the individual or fiduciary schedule and gain thresholds.",
   installmentLine (ok && couple) value,
   installmentLine (ok && head) value,
   installmentLine (ok && single) value,
   installmentLine (ok && mfs) value,
   installmentLine (ok && !person) value,
   numbers true ((PersonalLaw.reference true 3).getD 0) ++
      taxLine true "For §3402(q)(1), the third bracket reference uses the fourth. Other references use corresponding rates.",
   taxUnless true true "Only 2018 uses the unindexed paragraph (2) table.",
   taxLine true "Index the 2018 dollar amounts for 2025.",
   numbers true ((PersonalLaw.basePeriod 2025 12).getD 0) ++
      taxLine true "P.L. 119-21 §70101(b) applies beginning after 2025.",
   baseLine single 25,
   taxLine true "Disregard subsection (f)(8).",
   taxLine true "Paragraph (4) is repealed.",
   taxLine true "Replace §1(h)(1) capital-gain bracket references.",
   baseLine true z,
   baseLine true full,
   taxLine true "Use the applicable category.",
   baseLine true z,
   baseLine couple 77200,
   baseLine head 51700,
   baseLine (single || mfs) 38600,
   baseLine (!person) 2600,
   baseLine true full,
   baseLine couple 479000 ++ baseLine mfs 239500,
   baseLine head 452400,
   baseLine single 425800,
   baseLine (!person) 12700,
   baseLine true z ++ baseLine true full,
   taxLine true "Increase each applicable base amount by its indexed change.",
   numbers true 2017,
   baseLine true 50,
   taxLine true "Section 15 blending does not apply to this rate change."]
end TaxLaw.IncomeDeductionsLaw
