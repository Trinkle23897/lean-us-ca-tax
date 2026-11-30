import TaxLaw.CompanyBusinessTests
import TaxLaw.ChangingTheBaseYear
import TaxLaw.PreviousFamily
import TaxLaw.RepairAndPay

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California Realty
open Replacement (Potential Inspector Before19 Home19)

/-- Party, property and use classifications are legal facts. Apply
    the farm test parcel by parcel excluding a family home parcel.
    Interests in ordinary legal entities are outside both regimes. -/
inductive IntergenerationalAsset where
  | realty | cooperativeUnit | mobilehomeParkShare | marinaShare | ordinaryEntity
  deriving Repr, ToJson, FromJson, DecidableEq

def eligibleDwellingAsset (x : IntergenerationalAsset) := x != .ordinaryEntity

def propertyCategories (x : IntergenerationalAsset) : List Finding :=
  [instructionIf (eligibleDwellingAsset x) "Apply §104 with these special inclusions." ++
   instructionIf (!eligibleDwellingAsset x) "Exclude ordinary entity interests.",
   instructionIf (x == .cooperativeUnit) "Count cooperative unit or lot.",
   instructionIf (x == .mobilehomeParkShare) "Count pro rata §62.1 park share.",
   instructionIf (x == .marinaShare) "Count pro rata §62.5 marina share.",
   instructionIf (eligibleDwellingAsset x) "Present beneficial ownership may pass through lifetime or testamentary trust."]

def childDefinitions (x : Realty.Parties) : List Finding :=
  let rule := instructionIf true
  [instructionIf (Realty.family x) "Eligible links through these child categories.",
   rule "Birth child unless adopted by another before eighteen.",
   rule "Stepchild and spouse while relationship lasts. Ends on divorce or surviving stepparent’s remarriage after death.",
   rule "Child’s spouse until divorce or remarriage of surviving in-law after death.",
   rule "Adoption before age eighteen.",
   rule "Licensed foster parent with legal barrier to adoption before aging out. Relationship through date of death."]

def claimPrivacy (p : Inspector) : Finding :=
  instructionIf (Replacement.disclosure p) "Permit party, spouse, authorized representative, trustee or estate officer to inspect." ++
    instructionIf (!Replacement.disclosure p) "Claim closed to public inspection."

def lateClaimNotices (x : Potential) : List Finding :=
  let fee := Replacement.filingFee x
  [instructionIf x.firstDays.isSome "File within 45 days of first notice." ++
   instructionIf (Replacement.mayRenotify x) "May renotify with 60-day reappraisal deadline and fee warning.",
   amountIf true fee ++ instructionIf (fee > 0) "Authorized one-time fee capped at reasonable actual cost and $175." ++
   instructionIf (fee > 0 && !x.eligible) "Return fee on ineligibility."]

def fireClaimDetails (d : Date) (c : Realty.Claim) (available : Bool) : List Finding :=
  let fire := c.wildfire
  let extension := available && Realty.extension d c 36 c.claimDate
  [optionalDate (if extension then c.mailedSupplementalOrEscape.map (fun n => ISO.afterMonths n 36) else none) ++
     instructionIf extension "Exclude late-filing bar within three years of notice mailing. SB 293 effective January 1, 2026.",
   instructionIf (fire.any (fun y => y.reassessedUnder170 && y.incident != .other))
     "§170 reassessment after emergency for Palisades, Eaton, Hurst, Lidia, Sunset or Woodley fire.",
   instructionIf (fire.any (fun y => y.unrecordedChange && y.emergency.stamp <= y.assessmentIssued.stamp))
     "Assessment issued on or after emergency due to previously unrecorded change.",
   dateIf (fire.any (fun y => y.emergency.stamp <= d.stamp)) d ++
     instructionIf fire.isSome "Acquisition must be on or after disaster declaration, including probate transfer."]

def lateTransferYear : Realty.Award → Option Nat
  | .prospective y => some y
  | _ => none

def delayedTransferRows (award : Realty.Award) : List Finding :=
  let late := lateTransferYear award
  let adjustment := instructionIf late.isSome
  [adjustment "Before third-party disposition accept prospective claim.",
   countIf late.isSome (late.getD 0) ++ adjustment "Effective from filing assessment year's lien date.",
   adjustment "Adjust protected transfer value for both sources.",
   adjustment "Annual §51 adjustment.",
   adjustment "Subsequent construction."]

structure FormerHomeTransfer where
  priorLaw : Before19
  category : IntergenerationalAsset := .realty
  warning : Potential := ⟨none,none,false,0,false⟩
  viewer : Inspector := .publicReader
  deriving Repr, ToJson, FromJson

def oldProtectedClaim (x : FormerHomeTransfer) : Option (Realty.Award × Nat) := do
  let p := x.priorLaw
  let c := p.claim
  let t := p.transferred
  guard (Replacement.oldGoverned t && t.valid && (eligibleDwellingAsset x.category) &&
    c.claimDate.valid && t.stamp <= c.claimDate.stamp &&
    (c.endOfOccupancyOrThirdPartyTransfer.toList++c.mailedSupplementalOrEscape.toList).all
      (fun d => d.valid && t.stamp <= d.stamp))
  if c.wildfire.isSome then
    -- Distinguish historic transfer at death from the claimant's later
    -- acquisition. A residence filing is irrelevant under the old rule.
    let acquired := p.claimantAcquired
    guard (acquired.valid && t.stamp <= acquired.stamp && acquired.stamp <= c.claimDate.stamp)
    let datesOnly := {c with premises := .familyFarm true}
    guard (Realty.validateFamily t datesOnly).toOption.isSome
  return (Replacement.oldAward p, Replacement.protectedOld p)

def inheritedEarlier (x : FormerHomeTransfer) : List Finding :=
  let p := x.priorLaw
  let c := p.claim
  let day := p.transferred
  let answer := oldProtectedClaim x
  let awarded := ((answer.map Prod.fst).getD .unavailable)
  let allowed := awarded != .unavailable
  let value := (answer.map Prod.snd).getD 0
  let rule := instructionIf true
  let home := Replacement.principal p
  let grand := instructionIf p.fromGrandparent
  let inTime := ISO.within day 36 c.claimDate
  [amountIf allowed value ++ instructionIf (!allowed) "No exclusion awarded under this route." ++ reviewIf (answer.isNone && eligibleDwellingAsset x.category) "Check date, historic regime, notice and third-party transfer.",
   amountIf (allowed && home && !p.fromGrandparent && !p.fosterHomeGoingBackToBirthParent) value,
   instructionIf p.fosterHomeGoingBackToBirthParent "Foster child cannot return this previously protected home to biological parent under the principal-home exclusion.",
   amountIf (allowed && !home && !p.fromGrandparent) value,
   amountIf (allowed && p.fromGrandparent) value ++ grand "From March 27, 1996. Linking parents deceased. From 2006–07 ignore specified living stepparent in-laws.",
   instructionIf (p.fromGrandparent && p.grandchildGotParentResidence) "Include grandparent home under the other-property ceiling.",
   instructionIf home "Homeowner or disabled veteran eligibility by ownership and occupancy plus reasonably sized homesite.",
   amountIf answer.isSome (Replacement.unused p) ++ rule "Separate $1 million balance per grantor. Pool by election subject to each balance. §62(f) or §65(b) interests require original grantor.",
   rule "Apply relation and property definitions.",
   rule "Parent to child or reverse. Use date of death for will or intestacy.",
   grand "Grandparent to grandchild. Use date of death and deceased-parent rule."] ++
    childDefinitions c.parties ++
  [rule "Child of a qualifying child.",
   amountIf true p.fullCashBefore ++ rule "Adjusted §110.1 value immediately before transfer.",
   rule "Transferor grandparent, parent or child.",
   rule "Transferee grandchild, parent or child."] ++
    propertyCategories x.category ++
  [rule "Tax identification number accepted.",
   instructionIf p.eligibleRealtyAndCertifications "File with county assessor and substantiate.",
   rule "Transferee or authorized representative certifies relationship and claims under penalty of perjury.",
   instructionIf c.certifiedNoCompetingBaseTransfer "Transferor certification includes no §69.5 claim.",
   rule "Add applicable certifications.",
   rule "Certify principal residence status if residential.",
   rule "Identify earlier other-property transfers with values, location and statutory identifiers.",
   rule "One transferee may sign if both requirements hold.",
   rule "Actual knowledge and statement of all recipients’ eligibility.",
   rule "Sign under penalty of perjury.",
   rule "For foster case include certified court ruling and county statement of legal barrier. Substantiate upon request.",
   ratioIf (allowed && p.fullCashBefore > 0) value p.fullCashBefore ++ rule "Specify allocation of excess. Pro rata within each appraisal unit.",
   rule "BOE prescribes claim form after assessor consultation.",
   instructionIf (answer.isSome && day.stamp < 19900930 && inTime) "Within historic three-year period.",
   instructionIf (answer.isSome && day.stamp >= 19900930 && inTime && Realty.beforeEnd c c.claimDate) "Within three years and before third-party transfer.",
   optionalDate (c.mailedSupplementalOrEscape.map (fun n => ISO.afterMonths n 6)) ++ rule "Supplemental or escape notice opens independent six-month period."] ++
    fireClaimDetails p.claimantAcquired c (answer.isSome && p.transferPrecedesFire) ++
    [instructionIf c.wildfire.isSome "Special claim must precede January 1, 2031."] ++
    delayedTransferRows awarded ++
  [rule "Default start November 6, 1986.",
   rule "Fire rule covers parent transfers from November 6, 1986 and grandparent transfers from March 27, 1996.",
   rule "Parent or child of transferor is outside third-party cutoff.",
   instructionIf (!home) "Quarterly reports encouraged with parcel, amount, transferor identifiers and requested data.",
   rule "Voluntary and involuntary transfers.",
   dateIf (Replacement.oldGoverned day) day ++ instructionIf (day.stamp >= 20210216) "Apply Proposition 19.",
   grand "Reject deaths and changes before March 27, 1996.",
   claimPrivacy x.viewer] ++
    lateClaimNotices {x.warning with eligible := allowed} ++
    [rule "Missing reminder periods alone does not defeat a timely statutory claim."]

def propertyBeforeCut (day : Nat) : FormerHomeTransfer :=
  let c : Realty.Claim := ⟨true,.parentChild (.born false),.familyFarm true,⟨2021,3,4⟩,none,none,none⟩
  let d : Date := ⟨2021,2,day⟩
  { priorLaw := ⟨d,d,c,true,false,false,2021,false,false,false,910000,0,250000,250000,false⟩ }

theorem previous_other_property_limit_expires_mid_month :
    oldProtectedClaim (propertyBeforeCut 15) = some (.retroactive,90000) ∧
    oldProtectedClaim (propertyBeforeCut 16) = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
