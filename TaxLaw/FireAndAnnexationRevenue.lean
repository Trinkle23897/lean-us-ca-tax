import TaxLaw.LocalAgencyExchanges

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)

structure RiversideExchange where
  equity : TaxEquityInputs
  takesOverCountyFire25643 : Bool
  approved99c : Bool
  countyExchanged : Nat
  negotiatedReduction : Nat
  protectedJointServices : Nat
  deriving Repr, ToJson, FromJson

def fireExchangeCovered (r : RiversideExchange) :=
  r.equity.city.county == "Riverside" && Allot.qualifies r.equity.city &&
    r.takesOverCountyFire25643 && r.approved99c

-- The amount negotiated under section 99.03 is distinct from a
-- services-for-revenue amount protected under section 98(g).
def fireExchangeEquity (r : RiversideExchange) : Option TaxEquityInputs :=
  if fireExchangeCovered r && r.negotiatedReduction + r.protectedJointServices <= r.countyExchanged
  then some {r.equity with fireResponsibility9903 := r.negotiatedReduction,
                           servicesByJointResolution := r.protectedJointServices}
  else none

def riversideProtection (r : RiversideExchange) : List Finding :=
  let negotiated := fireExchangeEquity r
  let x := negotiated.getD r.equity
  let canPay := negotiated.isSome && ordinaryEquityValid x && Allot.eligibleFormula x.city
  [amountIf (fireExchangeCovered r) r.countyExchanged ++
    reviewIf (fireExchangeCovered r && negotiated.isNone) "Reconcile the negotiated section 98 adjustment with the amount exchanged and the protected service amount." ++
    amountIf negotiated.isSome x.fireResponsibility9903 ++
    shareIf canPay (Allot.allocation (itemizedEquity x)) 300,
   instructionIf (fireExchangeCovered r) "Qualifying Riverside city assuming county fire under Government Code 25643 by section 99(c) exchange."]

def riversideExample (adjustment : Nat) : RiversideExchange :=
  let q := cityLedger false
  ⟨{q with city := {q.city with county := "Riverside"}},true,true,140000,adjustment,40000⟩

theorem fire_exchange_respects_protected_services :
    (fireExchangeEquity (riversideExample 100000)).map
        (fun q => Allot.allocation (itemizedEquity q)/300) = some 599000 ∧
    (fireExchangeEquity (riversideExample 100001)).isNone = true := by decide +kernel

structure DevelopmentAnnexation where
  adoption : Date
  assessment : Date
  completion : Date
  divisionEnds : Option Date
  applicationAndCoveredTerritory : Bool
  consentingNonschoolAgenciesIncludingAnotherUpgrader : Bool
  disadvantagedCommunity : Bool
  noCurrentOrPreviousRedevelopment : Bool
  schoolAmountPreserved : Bool
  consentingDistrict56653 : Bool
  lastEqualizedTaxableValue : Nat
  annualRatePPM : Nat
  consentingAgencyLevy : Nat
  schoolsDue : Nat
  specifiedExcessPortion : Nat
  advanceForPlan : Nat
  qualifyingDebtLaw : Bool
  deriving Repr, ToJson, FromJson

def adoptedDevelopment (x : DevelopmentAnnexation) :=
  x.adoption.valid && x.adoption.stamp >= 20150101 &&
    Allot.annexPlan x.adoption (x.applicationAndCoveredTerritory &&
      x.consentingNonschoolAgenciesIncludingAnotherUpgrader && x.disadvantagedCommunity &&
      x.noCurrentOrPreviousRedevelopment && x.schoolAmountPreserved &&
      x.divisionEnds.any (fun d => d.valid && d.stamp > x.adoption.stamp))

def planExcessMicros (x : DevelopmentAnnexation) :=
  min (1000000*x.specifiedExcessPortion)
    (1000000*x.consentingAgencyLevy - x.lastEqualizedTaxableValue*x.annualRatePPM)

def developmentRevenueSplit (x : DevelopmentAnnexation) : List Finding :=
  let plan := adoptedDevelopment x
  let inTime := plan && x.assessment.valid && x.completion.valid &&
    x.assessment.stamp >= x.completion.stamp && x.completion.stamp >= x.adoption.stamp &&
    x.divisionEnds.any (fun d => x.assessment.stamp < d.stamp)
  let active := inTime && x.assessment.stamp < 20250101 && x.consentingDistrict56653
  let excess := planExcessMicros x
  let rule := instructionIf plan
  [rule "Include adopted development plan with application service-financing plan.",
   rule "Use statutory organization definitions.",
   rule "Local agency within section 95(a) excludes school entity.",
   rule "Consent through governing body resolution.",
   rule "Territory comprises covered land in filed application.",
   dateIf plan x.completion ++ rule "Certificate under Government Code 56020.5.",
   rule "Disadvantaged unincorporated community under Government Code 56033.5.",
   rule "Filing agency and one or more consenting agencies improving structures may agree.",
   instructionIf active "Divide participating agencies' specified revenues upon effective completion.",
   shareIf active (x.lastEqualizedTaxableValue*x.annualRatePPM) 1000000 ++ amountIf active x.schoolsDue ++ shareIf active (x.consentingAgencyLevy*1000000-excess) 1000000 ++ instructionIf active "Prior-roll baseline at current levy, protected schools and amount retained by consenting agency.",
   shareIf active excess 1000000 ++ amountIf active x.advanceForPlan ++ instructionIf active "Excess to consenting special district infrastructure fund. Use advances solely for plan and repay from these receipts.",
   optionalDate x.divisionEnds ++ instructionIf x.divisionEnds.isNone "Specify termination date.",
   instructionIf (plan && x.qualifyingDebtLaw) "Authorize debt conforming to Government Code 53506 and 53510 or district principal act.",
   instructionIf (!x.schoolAmountPreserved) "School tax reduction prevents approval.",
   instructionIf (!x.noCurrentOrPreviousRedevelopment) "Existing or former redevelopment territory prevents approval.",
   instructionIf (x.adoption.stamp >= 20250101) "Repealed January 1, 2025. No new authorization." ++ reviewIf (inTime && x.assessment.stamp >= 20250101) "Review survival of prior agreed obligations after repeal."]

def developmentSample (year : Nat) : DevelopmentAnnexation :=
  ⟨⟨year,1,1⟩,⟨year,7,1⟩,⟨year,5,20⟩,some ⟨2027,1,1⟩,true,true,true,true,true,true,
    14000000,2500,38000,45000,5000,1000,true⟩

theorem development_repeal_protects_end_date :
    adoptedDevelopment (developmentSample 2024) = true ∧
    planExcessMicros (developmentSample 2024) = 3000000000 ∧
    adoptedDevelopment (developmentSample 2025) = false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
