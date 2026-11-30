import TaxLaw.SharesOfForeignInsurer

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def incomeUnderInsuranceChapter (x : CoveredPolicy) : List Finding :=
  let r := insuranceOwnerResult x
  let a := x.reserve
  let ok := r.isSome && x.issuingSubjectUnderL
  let n := amountIf ok
  let life := amountIf (ok && a.lifeOrAnnuity)
  let other := amountIf (ok && !a.lifeOrAnnuity)
  let excluded := policyExempt a.policy false
  [optionalAmount (r.map (·.ordinaryBeforeRPIICoordination)) ++
     reviewIf r.isNone "Check premiums, per-activity income, stock interests and all-year status.",
   n (insuranceGross x),n (insuranceNet953 x),amountIf (ok && excluded) (insuranceNet953 x),
   instructionIf ok "Apply modified subchapter L.",n (x.barredLifeNOL+x.barredCapitalLoss),
   life x.barredLifeNOL,other x.barredCapitalLoss,
   n x.grossOrEarnedPremium,life x.grossOrEarnedPremium,life (x.reserveAtOpening-reserve954 a),
   life (reserve954 a-x.reserveAtOpening),other x.grossOrEarnedPremium,n (insuranceNet953 x),n (reserve954 a),
   n (contractualCost x)]
def electionForRelatedCoverage (x : CoveredPolicy) : List Finding :=
  let r := insuranceOwnerResult x
  let ok := r.isSome
  let a := x.owner
  let related := r.any (·.special)
  let e := r.any (·.connected)
  let ratio := fun (f : Markets.Fraction) => ratioIf ok f.owned f.total
  let high := a.insuredGroupHigh
  let threshold := Overseas.meetsOne high (fun p => 5*p.owned ≥ p.total)
  let amt := fun f => optionalAmount (r.map f)
  let n := amt CurrentlyInsured.relatedInclusion
  let yes := instructionIf
  let sale := r.any (·.specialSaleRule)
  [yes related "Special RPII ownership and distribution rules.",ratio a.actualShare,
   yes (Overseas.insuranceAny a.shareholderGroup) "At least one quarter by vote or value.",n,
   amountIf (ok && relatedSpecialContract x) (insuranceNet953 x),
   yes (!threshold) "Insured interests below both limits throughout.",
   ratio high.vote,ratio high.value,yes threshold "Include indirect insured and related ownership.",
   ratio (rpiiWeight x),
   yes e "ECI election substitutes for special ownership treatment.",
   yes e "Effective election for covered year.",amountIf e (relatedGrossNet x),
   yes (e && a.treatyWaived) "Waive treaty relief except for §884.",
   yes a.taxSecured "Tax payment requirements satisfied.",
   yes (a.everDisqualifiedAfter1986 || disqualifiedInsurance a) "Bar a new election.",
   yes (r.any (·.eciContinues)) "Continue unless revoked with consent.",
   yes (e && disqualifiedInsurance a) "Stop next year.",
   amountIf e 0,countIf (disqualifiedInsurance a) a.regularCFCRun,
   yes a.isMutual "Mutual company.",yes a.isMutual "Apply related coverage rules.",
   yes a.isMutual "Count policyholders as shareholders.",yes a.isMutual "Reflect prescribed mutual adjustments.",
   n,amt CurrentlyInsured.usOnlyShare,amt CurrentlyInsured.relatedBase,ratio a.totalActualUS,
   yes related "Only shareholder distributions enter the first calculation.",
   amt CurrentlyInsured.allEarningsShare,
   yes related "Coordinate the two pro rata tests without duplicate inclusion.",
   yes (connectedPolicy x) "Related insured.",yes x.insuredShareholderOrRelated "Shareholder or §954(d)(3) related party.",
   yes x.directorPartnerOrEmploymentLiability "Covered service liability creates deemed relationship.",
   yes sale "§1248 applies despite subsection (c)(3) exceptions.",
   yes sale "Deemed qualifying stockholder.",yes sale "Deemed CFC.",
   yes related "Apply §953 regulations.",yes related "Include cross-insurance arrangements covered by anti-avoidance rules.",
   yes (related && !connectedPolicy x) "Check prescribed shareholder exclusions where no related party is insured."]
def electToBeDomestic (x : CoveredPolicy) : List Finding :=
  let r := insuranceOwnerResult x
  let a := x.owner
  let now := r.any (·.domestic)
  let future := r.any (·.domesticContinues)
  let first := now && a.domestic == .making
  let old := amountIf now a.pre1988Earnings
  let ceased := a.domestic == .firstWithout
  let yes := instructionIf
  [yes now "§953(d) treatment.",yes (Overseas.insuranceAny a.shareholderGroup) "Any-stock shareholder test with 25% threshold.",
   yes x.reserve.policy.subchapterL "Qualifying subchapter L issuer.",yes a.taxSecured "Payment secured.",
   yes (now && a.treatyWaived) "Election with treaty waiver.",yes now "Treat corporation as domestic.",
   yes future "Election continues subject to revocation with consent.",
   yes (now && !future) "Failure terminates election after the current year.",
   amountIf now a.consolidatedLoss,
   yes first "Deemed §354 inbound transfer of all assets on first day under §367.",
   amountIf first a.pre1988Earnings,amountIf now a.fromPre1988Earnings,
   old,yes now "Apply statutory exceptions to the earlier earnings.",old,old,amountIf now a.reinvested1987,
   yes ceased "Outbound §367 treatment.",yes ceased "Former election.",yes ceased "First year without it.",
   yes ceased "Deem first-day §354 transfer of all property abroad.",
   optionalAmount (r.map (·.firstYearAssessment)),
   amountIf first (min 1500000 (DRD.ratio 3 400 a.capitalAndSurplus1987)),
   shareIf first (3*a.capitalAndSurplus1987) 400,amountIf first 1500000]
def insurer953Rows (x : CoveredPolicy) : List Finding :=
  incomeUnderInsuranceChapter x ++ electionForRelatedCoverage x ++ electToBeDomestic x ++
    homeCountryFindings x.reserve.policy (insuranceNet953 x)
end TaxLaw.CorporateEarningsLaw
