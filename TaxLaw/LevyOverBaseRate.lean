import TaxLaw.PensionRate
import TaxLaw.ChangesInAreaBase

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)

structure AdditionalPropertyLevy where
  proposal : Allot.Levy
  pensionBudgetAdopted : Option Date
  amountCollectedAtUnauthorizedRate : Nat
  bell : Bool
  unableToLocateByEnd2011 : Nat
  districtADA : Nat
  allDistrictADA : Nat
  certifiedAdminCost : Nat
  deriving Repr, ToJson, FromJson

def rateLimit1983 (q : AdditionalPropertyLevy) :=
  let r := q.proposal
  let earlier := q.pensionBudgetAdopted.any (fun d => d.valid && d.stamp <= 19830701)
  max r.prior1982 (if earlier then r.prior1983 else 0)

def oldLocalRates (q : AdditionalPropertyLevy) : List Finding :=
  let r := q.proposal
  let bond := r.voterApproval.stamp < 19780701 &&
    (r.need == .bondGO || r.need == .acquisitionImprovementBondTwoThirds)
  let applies := (r.fiscal == 1983 || r.fiscal == 1984) && !bond
  let excess := applies && r.proposed > rateLimit1983 q
  [countIf applies (rateLimit1983 q) ++ instructionIf applies "Limit local section 93(a) rate under Article XIII section 20.",
   amountIf excess q.amountCollectedAtUnauthorizedRate ++ instructionIf excess "Reduce allocation dollar for dollar.",
   shareIf excess (q.amountCollectedAtUnauthorizedRate*q.districtADA) q.allDistrictADA ++ instructionIf excess "Distribute within agency to elementary, high and unified districts.",
   instructionIf bond "Voter-approved pre-July 1978 local bond obligation."]

def cityPensionRate (q : AdditionalPropertyLevy) : List Finding :=
  let r := q.proposal
  let ok := (Allot.pension r).toOption.isSome
  let z := Allot.checkRate r
  let ordinary := ok && Allot.lawfulPurpose r
  let charter := ok && r.need == .pension && r.charter.isSome
  let granted := ok && z.charterHere
  let audit := ok && z.auditorPriorVerificationRequired
  let over := ok && !z.ordinaryHere && !granted && q.amountCollectedAtUnauthorizedRate > 0
  let bell := over && q.bell && ordinary && r.need == .pension &&
       r.fiscal >= 2007 && r.fiscal <= 2009
  let (refund,school) := Allot.excess r.fiscal bell q.amountCollectedAtUnauthorizedRate q.unableToLocateByEnd2011
  let c := r.charter.getD ⟨false,false,false,false,0,0,0,0⟩
  let schoolShare := fun (pay : Bool) => shareIf pay (school*q.districtADA) q.allDistrictADA
  [instructionIf (ok && (z.ordinaryHere || granted)) "Authorized section 93(a) additional rate." ++ instructionIf (ok && !z.ordinaryHere && !granted) "Disallow proposed additional rate." ++ reviewIf (!ok) "Check year, levy date and approval dates.",
   instructionIf (ordinary && (r.need == .bondGO || r.need == .acquisitionImprovementBondTwoThirds)) "Pre-July 1978 GO debt or two-thirds realty bonds after June 4, 1986.",
   instructionIf (ordinary && r.need == .specifiedWater) "Specified state, federal or public water contracts or obligations.",
   instructionIf (ordinary && r.need == .leasePurchase) "Historical lease purchase rate imposed in 1982–83.",
   instructionIf (ordinary && r.need == .pension) "Historical pension rate imposed in 1982–83 or 1983–84.",
   instructionIf (ordinary && r.need == .paramedicLibraryZoo) "Prior paramedic, library or zoo levy.",
   instructionIf (ordinary && r.need == .indebted5544_2) "Prior section 5544.2 debt service levy.",
   countIf ok (max r.prior1982 r.prior1983) ++ instructionIf (ordinary && Allot.higher r) "Necessary bond, water or lease payment can exceed prior rate." ++ countIf (ok && r.cuttingWaterPrices) r.prior1984,
   instructionIf granted "Charter city fire and police retirement exception.",
   instructionIf (charter && c.firePoliceRetirementInCharter && r.voterApproval.stamp < 19780701) "Charter system with timely approval.",
   instructionIf (charter && r.prior1983 == 0) "No separate 1983–84 retirement rate.",
   instructionIf (charter && c.unlimitedCPI) "Uncapped CPI adjustment.",
   instructionIf (charter && c.closedToNew) "System closed to new hires permanently.",
   instructionIf (charter && c.lostCOLACaseBefore1985) "Unsuccessful pre-1985 litigation to limit adjustment.",
   ratioIf charter c.postJuly1985VoteYes c.eligibleVotesCast ++ instructionIf charter "Require at least sixty percent voting on question after July 1, 1985.",
   shareIf charter (3*c.allObligations) 4 ++ dateIf charter ⟨2034,6,30⟩ ++ instructionIf charter "Dedicate proceeds solely to these retirement obligations through sunset.",
   amountIf (over && !bell) school ++ schoolShare (over && !bell) ++ instructionIf (over && !bell) "Offset excess dollar for dollar. Allocate to K-12 districts by attendance.",
   instructionIf bell "Bell pension overcollection during specified three fiscal years.",
   amountIf bell q.amountCollectedAtUnauthorizedRate ++ dateIf bell ⟨2010,12,31⟩ ++ instructionIf bell "City must pay Los Angeles County.",
   amountIf bell refund ++ instructionIf bell "County refunds taxpayers by customary practice.",
   dateIf bell ⟨2011,12,31⟩ ++ schoolShare bell,
   amountIf bell school ++ instructionIf bell "Ordinary sanction limited to unrefunded balance.",
   amountIf bell q.certifiedAdminCost ++ instructionIf bell "Reimburse reasonable actual costs including A-87.",
   instructionIf audit "Auditor verifies proposed pension extension or increase beforehand.",
   instructionIf audit "Supply necessary documentation as auditor directs.",
   instructionIf (audit && z.auditorMustRejectExcess) "Auditor must reject excess.",
   amountIf audit q.certifiedAdminCost ++ instructionIf audit "Jurisdiction reimburses actual reasonable verification cost.",
   instructionIf ok "Constitutional maximum under Article XIII section 20."]

def finalRetirementRate (july : Bool) : AdditionalPropertyLevy :=
  let r := Allot.charterOnly 675000
  let d := if july then Date.mk 2034 7 1 else Date.mk 2034 6 30
  ⟨{r with fiscal := Supp.fiscal d, levyDate := d},none,0,false,0,300,1200,50⟩

theorem charter_exception_expires_on_new_fiscal_year :
    (Allot.checkRate (finalRetirementRate false).proposal).charterHere = true ∧
    (Allot.checkRate (finalRetirementRate true).proposal).auditorMustRejectExcess = true := by
  decide +kernel

def earlyRateTest (day : Nat) : AdditionalPropertyLevy :=
  let s := Allot.charterOnly 675000
  let r := {s with fiscal := 1983, levyDate := Date.mk 1983 9 6, prior1982 := 3, prior1983 := 4, charter := none}
  ⟨r,some ⟨1983,7,day⟩,2000,false,0,300,1200,0⟩

theorem late_pension_resolution_loses_higher_rate :
    rateLimit1983 (earlyRateTest 1) = 4 ∧ rateLimit1983 (earlyRateTest 2) = 3 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
