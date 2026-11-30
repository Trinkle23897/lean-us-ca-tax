import TaxLaw.FranchiseRightsAdministration
import TaxLaw.ProtectedHome
import TaxLaw.InterestOnTax

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- Personal income underpayment/overpayment percentages in chronological
-- half-years starting in 2002. FTB "Interest and estimate penalty rates".
-- Reuse the ordinary §19521 schedule from 2025 through 2026.
def personalThrough2024 : List (Nat × Nat) :=
  [(7,6),(6,5),(5,4),(4,5),(6,7),(8,8),(8,7),(5,5),
   (4,4),(4,3),(4,3),(3,3),(3,3),(3,3),(3,3),(4,4),
   (4,4),(5,6),(5,5),(3,3),(3,3),(5,7),(7,8)]
def personalRateBP (day : Date) : Option Nat := do
  guard (day.valid && 2002 ≤ day.year && day.year ≤ 2026)
  if day.year ≥ 2025 then return Reciprocal.rateCA day.stamp false
  let halves ← personalThrough2024[day.year-2002]?
  return 100 * (if day.month < 7 then halves.1 else halves.2)
def interestInterval (first last : Date) (year : Nat) (july : Bool) : Option Reciprocal.Span := do
  let start : Date := ⟨year,if july then 7 else 1,1⟩
  let stop := Procedure.months start 6
  let covered := min (civilDay stop) (civilDay last) - max (civilDay start) (civilDay first)
  let rate ← personalRateBP start
  return ⟨covered,rate,(Date.mk year 2 29).valid⟩
def personalSpans (receipt returned : Date) : Option (List Reciprocal.Span) := do
  guard (receipt.valid && returned.valid && 2002 ≤ receipt.year && returned.year ≤ 2026 &&
    receipt.stamp ≤ returned.stamp)
  let years := (List.range (returned.year+1-receipt.year)).map (·+receipt.year)
  let halves ← years.mapM fun year => [false,true].mapM (interestInterval receipt returned year)
  let periods := halves.flatten
  guard ((periods.map Reciprocal.Span.days).sum == civilDay returned - civilDay receipt)
  return periods
def personalInterest (principalCents : Nat) (receipt returned : Date) :=
  (personalSpans receipt returned).map (Reciprocal.interestCents principalCents)
set_option maxRecDepth 16000 in
theorem annual_rate_change :
    personalRateBP ⟨2002,7,1⟩ = some 600 ∧
    personalRateBP ⟨2024,2,29⟩ = some 700 ∧
    personalInterest 36500 ⟨2025,6,30⟩ ⟨2025,7,2⟩ = some 15 ∧
    personalInterest 36500 ⟨2025,6,30⟩ ⟨2027,7,2⟩ = none := by decide +kernel

inductive OwnerRelation where
  | investor | spouse | formerSpouse | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure HistoricDebt where
  part10Underpayment : Bool
  taxYearEnded : Date
  attributableToThisShelter : Bool
  deriving Repr, ToJson, FromJson
def oldShelterDebt (d : HistoricDebt) :=
  d.part10Underpayment && d.taxYearEnded.valid && d.taxYearEnded.stamp ≤ 20001231 &&
    d.attributableToThisShelter
structure InvestorFindings where
  potential6112 : Bool
  irsPenalties : List Nat
  ftbPenalties : List Nat
  investorDebt : HistoricDebt
  investorLiableThroughOwnership : Bool
  createdPromotedOperatedManagedOrControlled : Bool
  reasonableBeliefThenMoreLikelyThanNotProper : Bool
  owner : OwnerRelation
  principalResidence : Bool
  declaredHomestead704910 : Bool
  deriving Repr, ToJson, FromJson
def federalShelterPenalty (p : InvestorFindings) := p.irsPenalties.contains 6700 || p.irsPenalties.contains 6701
def stateShelterPenalty (p : InvestorFindings) := p.ftbPenalties.contains 19177 || p.ftbPenalties.contains 19178
def abusiveShelter (p : InvestorFindings) :=
  p.potential6112 && (federalShelterPenalty p || stateShelterPenalty p)
def investorLiability (p : InvestorFindings) :=
  oldShelterDebt p.investorDebt && p.investorLiableThroughOwnership && abusiveShelter p
def protectedInvestor (p : InvestorFindings) :=
  p.owner != .other && investorLiability p && !p.createdPromotedOperatedManagedOrControlled &&
    p.reasonableBeliefThenMoreLikelyThanNotProper
def qualifyingHome (p : InvestorFindings) := p.principalResidence || p.declaredHomestead704910

inductive HomeAction where
  | levyOnHome | levyOnTransactionProceeds | recorded7150Lien | postBankruptcyRecordedLien | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure ResidenceClaim where
  findings : InvestorFindings
  basis : HistoricDebt
  action : HomeAction
  noticeUsingFtbInstructions : Option Date
  proofOfBasisAndOwnership : Option Date
  noticeInWriting : Bool
  ftbTookSaleProceedsOn : Option Date
  proceedsCents : Nat
  intendedReturnDate : Option Date
  otherDebtExcludingProtectedUnderpaymentCents : Nat
  denialMailed : Option Date
  denialNotified : Option Date
  suitOn : Option Date
  deriving Repr, ToJson, FromJson
def levyOnHome (r : ResidenceClaim) :=
  r.action == .levyOnHome || r.action == .levyOnTransactionProceeds
def lienOnHome (r : ResidenceClaim) :=
  r.action == .recorded7150Lien || r.action == .postBankruptcyRecordedLien
def fullyNotified (r : ResidenceClaim) :=
  r.noticeUsingFtbInstructions.any Date.valid && r.proofOfBasisAndOwnership.any Date.valid
def homeProtected (r : ResidenceClaim) :=
  fullyNotified r && oldShelterDebt r.basis && qualifyingHome r.findings && protectedInvestor r.findings
def proceedsClaim (r : ResidenceClaim) :=
  r.proceedsCents > 0 && (levyOnHome r || lienOnHome r) && r.noticeInWriting &&
    r.ftbTookSaleProceedsOn.any (fun d => d.valid && 20020101 < d.stamp &&
      r.noticeUsingFtbInstructions.any (fun n => n.valid && d.stamp ≤ n.stamp))
def withinHomeYear (r : ResidenceClaim) :=
  r.ftbTookSaleProceedsOn.any fun d =>
    let endDate := (Procedure.months d 12).stamp
    let timely (p : Date) := p.valid && d.stamp ≤ p.stamp && p.stamp < endDate
    r.noticeUsingFtbInstructions.any timely && r.proofOfBasisAndOwnership.any timely
def proceedsDue (r : ResidenceClaim) := homeProtected r && proceedsClaim r && withinHomeYear r
def homeInterest (r : ResidenceClaim) : Option Nat := do
  guard (proceedsDue r)
  let d ← r.ftbTookSaleProceedsOn
  let paid ← r.intendedReturnDate
  guard (r.noticeUsingFtbInstructions.any (fun n => n.stamp ≤ paid.stamp) &&
         r.proofOfBasisAndOwnership.any (fun n => n.stamp ≤ paid.stamp))
  personalInterest r.proceedsCents d paid
def proceedsAllocation (amount otherDebt : Nat) := (min amount otherDebt, amount-otherDebt)
theorem allocation_conserves_proceeds (principal interest otherDebt : Nat) :
    let paid := proceedsAllocation (principal+interest) otherDebt
    paid.1+paid.2 = principal+interest ∧ paid.1 ≤ otherDebt := by
  unfold proceedsAllocation
  dsimp
  omega

def homeSuitLast (r : ResidenceClaim) : Option Date := do
  let received ← r.ftbTookSaleProceedsOn
  guard (received.valid && r.denialNotified.all Date.valid)
  return Procedure.later (Procedure.months received 12)
      (r.denialNotified.map (California.Statute.plusDays 90))
def deemedHomeDenial (r : ResidenceClaim) (on : Date) :=
  proceedsClaim r && on.valid && r.noticeUsingFtbInstructions.any (fun n =>
    (Procedure.months n 6).stamp < on.stamp) &&
    r.denialMailed.all (fun mailed => mailed.valid && on.stamp < mailed.stamp)
def actionOnDenial (r : ResidenceClaim) (on : Date) :=
  proceedsClaim r && on.valid && r.noticeUsingFtbInstructions.any (fun n => n.stamp ≤ on.stamp) &&
    ((r.denialNotified.toList ++ r.denialMailed.toList).any (fun d => d.valid && d.stamp ≤ on.stamp) ||
     deemedHomeDenial r on)
def timelyHomeAction (r : ResidenceClaim) :=
  r.suitOn.any fun d => actionOnDenial r d && (homeSuitLast r).any (fun last => d.stamp ≤ last.stamp)

def residenceRows (src : String) (r : ResidenceClaim) : Plan Effect :=
  let p := r.findings
  let old := oldShelterDebt r.basis && abusiveShelter p
  let owner := qualifyingHome p && protectedInvestor p
  let levy := levyOnHome r
  let lien := lienOnHome r
  let due := proceedsDue r
  let interest := homeInterest r
  let paid := proceedsAllocation (r.proceedsCents + interest.getD 0) r.otherDebtExcludingProtectedUnderpaymentCents
  let request := proceedsClaim r
  let last := homeSuitLast r
  let canSue := r.suitOn.any (actionOnDenial r)
  ⟨src,[
    directRow (levy && homeProtected r) "Bar the levy on the home or proceeds of sale or another home transaction.",
    directRow (levy && old) "Levy is based on a historic shelter underpayment.",
    directRow (levy && owner) "Protected residence owned by an innocent investor.",
    directRow (lien && homeProtected r) "Release the recorded state lien without satisfaction, including covered bankruptcy liens.",
    directRow (lien && old) "Lien is based on a historic shelter underpayment.",
    directRow (lien && owner) "Protected residence owned by an innocent investor.",
    directRow (levy || lien) "Use this section's shelter, investor and residence definitions.",
    directRow (abusiveShelter p) "Both abusive-shelter requirements met.",
    directRow p.potential6112 "Potentially abusive under IRC §6112.",
    directRow (federalShelterPenalty p || stateShelterPenalty p) "Covered sanction imposed for this shelter.",
    directRow (federalShelterPenalty p) "IRS penalty under §6700 or §6701.",
    directRow (stateShelterPenalty p) "FTB penalty under §19177 or §19178.",
    directRow (protectedInvestor p) "Qualifying investor, spouse or former spouse.",
    directRow (investorLiability p) "Ownership-related Part 10 underpayment in a year ending no later than December 31, 2000.",
    directRow (!p.createdPromotedOperatedManagedOrControlled) "No responsibility for creating, promoting, operating, managing or controlling the shelter.",
    directRow p.reasonableBeliefThenMoreLikelyThanNotProper "Required belief during the affected years.",
    directRow (qualifyingHome p) "Principal residence includes a declared homestead under CCP §704.910.",
    directRow (!fullyNotified r) "Give the prescribed notice and substantiate the basis and ownership.",
    [clause request False (.instruction "Written notice is a request for sale proceeds."),
     clause due False (.instruction "Return proceeds collected by levy or lien satisfaction, subject to the statutory offset.")],
    [clause request False (.deadline (Procedure.months (r.noticeUsingFtbInstructions.getD r.basis.taxYearEnded) 6)),
     clause (r.suitOn.any (deemedHomeDenial r)) False (.instruction "Owner may elect deemed denial and sue before mailing of denial.")],
    [clause due False (.instruction "Add §19521 interest from FTB receipt until return."),
     clause interest.isSome False (.cents (interest.getD 0)),
     clause (due && interest.isNone) False (.review "Verify payment date and personal interest rates outside 2002–2026.")],
    [clause due False (.instruction "Credit other obligations first, excluding protected underpayments. Return the remainder."),
     clause interest.isSome False (.cents paid.1),clause interest.isSome False (.cents paid.2)],
    [clause (request && !withinHomeYear r) False (.instruction "Both notice and proof must precede expiration of one year from receipt."),
     clause (r.ftbTookSaleProceedsOn.any (fun d =>
       (r.noticeUsingFtbInstructions.toList ++ r.proofOfBasisAndOwnership.toList).any (fun p => p.stamp < d.stamp)))
       False (.review "Confirm whether an earlier notice or proof concerning the residence also applies to the sale proceeds.")],
    directRow canSue "Owner may sue FTB for all or part of sale proceeds subject to the filing period.",
    [clause (request && last.isSome) False (.deadline (last.getD r.basis.taxYearEnded)),
     clause (timelyHomeAction r) False (.instruction "Suit filed by the later of one year after receipt or 90 days after denial notification.")],
    directRow canSue "Apply §19382 action procedures except as modified here."]⟩

def formerSpouseCase : ResidenceClaim :=
  let old : HistoricDebt := ⟨true,⟨2000,12,31⟩,true⟩
  ⟨⟨true,[],[19178],old,true,false,true,.formerSpouse,false,true⟩,old,.postBankruptcyRecordedLien,
    some ⟨2025,7,1⟩,some ⟨2025,7,1⟩,true,some ⟨2025,6,30⟩,36500,some ⟨2025,7,2⟩,2700,none,none,none⟩
theorem residence_year_and_silence :
    let c := formerSpouseCase
    homeProtected c ∧ proceedsDue c ∧
    proceedsDue {c with proofOfBasisAndOwnership := some ⟨2026,6,30⟩} = false ∧
    deemedHomeDenial c ⟨2026,1,1⟩ = false ∧ deemedHomeDenial c ⟨2026,1,2⟩ ∧
    homeProtected {c with basis := {c.basis with taxYearEnded := ⟨2001,1,1⟩}} = false := by
  decide +kernel

end TaxLaw.StateProcedureLaw
