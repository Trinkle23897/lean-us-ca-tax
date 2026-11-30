import TaxLaw.ForeignTrustBecomesOwned

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TrustIncome

structure OwnerInstrument where
  base : Powers
  consent : Adverse
  noticeOrDelay : Bool := false
  marriedAtCreation : Bool := false
  separatedByDecreeAtCreation : Bool := false
  laterMarriageEffective : Bool := false
  powerHeldOnlyByImputedSpouse : Bool := false
  foreignGrantor : Bool := false
  absolutelyRevocableByGrantorOrWithSubservientConsent : Bool := false
  duringLifeOnlyDistributableToGrantorOrSpouse : Bool := false
  taxableCompensationPortion : Bool := false
  cfcTreatedAsDomestic : Bool := false
  for1297 : Bool := false
  purportedGiftFromPartnershipOrForeignCorporation : Bool := false
  usBeneficiaryNonSaleTransfersToForeignGrantor : Nat := 0
  excludedGiftsToThatGrantor : Nat := 0
  overseas : Option History679 := none
  postponement : Bool := false
  ownedWithoutPostponement : Bool := true
  corpusStandard : Bool := false
  accumulationForCurrentBeneficiaryAtDeath : Bool := false
  minorAge : Nat := 21
  legalDisability : Bool := false
  trusteeCorpusPower : Bool := false
  futureIncome : Bool := false
  grantorSupportOutOfCorpus : Nat := 0
  otherRetainedAfterRelease : Bool := false
  otherOnlySupportAsTrustee : Bool := false
  otherSupportFromIncome : Nat := 0
  otherSupportFromCorpus : Nat := 0
  otherDisclaimed : Bool := false
  deriving Repr, ToJson, FromJson

namespace OwnerInstrument
def spouse (x : OwnerInstrument) :=
  (x.marriedAtCreation && !x.separatedByDecreeAtCreation) || x.laterMarriageEffective
def exemptRestriction (x : OwnerInstrument) :=
  x.absolutelyRevocableByGrantorOrWithSubservientConsent || x.duringLifeOnlyDistributableToGrantorOrSpouse ||
    x.taxableCompensationPortion || x.cfcTreatedAsDomestic || x.for1297
def takesPower (x : OwnerInstrument) := !x.powerHeldOnlyByImputedSpouse || x.spouse
def valid674 (x : OwnerInstrument) :=
  x.base.dispose.listedException != .qualifyingMinorOrDisabled || x.minorAge<21 || x.legalDisability
def powers (x : OwnerInstrument) : Powers :=
  let a := x.base
  let r := a.revertsToGrantor
  let exclude := (x.postponement && !x.ownedWithoutPostponement) || !x.takesPower
  let control := a.dispose
  {a with
    currentInclusionOr672fException:=a.currentInclusionOr672fException || x.exemptRestriction
    revertsToGrantor:={r with valueAtInception:=if exclude then 0 else r.valueAtInception}
    dispose:=
      {control with
        beneficialEnjoymentControlledWithoutAdverseParty:=x.takesPower && control.beneficialEnjoymentControlledWithoutAdverseParty
        listedException:=if x.valid674 then control.listedException else .none}
    admin:=if x.takesPower then a.admin else ⟨false,false,false,false,false,false,false⟩
    revestByGrantorOrNonadverse:=x.takesPower && a.revestByGrantorOrNonadverse
    benefitsGrantorOrSpouseWithoutAdverseConsent:=x.takesPower && a.benefitsGrantorOrSpouseWithoutAdverseConsent
    eligiblePolicyPremiumWithoutAdverseConsent:=x.takesPower && a.eligiblePolicyPremiumWithoutAdverseConsent
    foreignTransferor679:=a.foreignTransferor679 || x.overseas.any (·.owns)
    otherDisclaimedPromptlyOrOnlyUnexercisedSupport:=a.otherDisclaimedPromptlyOrOnlyUnexercisedSupport ||
        x.otherDisclaimed || x.otherOnlySupportAsTrustee }

def split (x : OwnerInstrument) : Option OwnerSplit := do
  guard (x.overseas.all (·.valid))
  let s ← (assignPowers x.powers).toOption
  let n := if x.otherOnlySupportAsTrustee && !x.otherDisclaimed then min s.separateTrust x.otherSupportFromIncome else 0
  return { s with otherIncomePower:=s.otherIncomePower+n,separateTrust:=s.separateTrust-n }

def amount (x : OwnerInstrument) (enabled : Bool) :=
  knownDollars (if enabled then x.split.map (·.grantorOrTransferor) else none)

def tests672 (x : OwnerInstrument) : List EstimateLine :=
  let p := x.consent
  let sub := !adverse p && p.statutoryRelatedOrSubordinate
  let t := metTest
  let us := x.foreignGrantor && x.usBeneficiaryNonSaleTransfersToForeignGrantor>0
  [t (adverse p),t (!adverse p),t sub,t (sub && x.base.dispose.spouseLivingWithGrantor),
   t (sub && !x.base.dispose.spouseLivingWithGrantor),t (subordinate p),
   taxLine x.noticeOrDelay "Delay or prior notice does not extinguish the power.",
   t x.spouse,t (x.marriedAtCreation && !x.separatedByDecreeAtCreation),t x.laterMarriageEffective,
   t x.separatedByDecreeAtCreation,t x.powers.currentInclusionOr672fException,t x.exemptRestriction,
   t x.absolutelyRevocableByGrantorOrWithSubservientConsent,t x.duringLifeOnlyDistributableToGrantorOrSpouse,
   t x.taxableCompensationPortion,t (x.for1297 || x.cfcTreatedAsDomestic),t x.cfcTreatedAsDomestic,t x.for1297,
   taxLine x.purportedGiftFromPartnershipOrForeignCorporation "Secretary may recharacterize to prevent avoidance.",
   t us,t x.foreignGrantor,t us,
   baseLine us (x.usBeneficiaryNonSaleTransfersToForeignGrantor-x.excludedGiftsToThatGrantor),
   taxLine x.foreignGrantor "Check foreign grantor regulations."]

def tests673 (x : OwnerInstrument) : List EstimateLine :=
  let r := x.powers.revertsToGrantor
  let no := r.solelyBeforeAge21DeathLinealDescendantOwnsAllPresent
  [x.amount (reversion r),metTest no,metTest no,metTest no,baseLine no 0,
   rateAtRow (r.portionAtInception>0) r.valueAtInception r.portionAtInception,
   taxLine x.postponement "Retest from the effective date and preserve the prior noninclusion."]

def tests674 (x : OwnerInstrument) : List EstimateLine :=
  let d := x.powers.dispose
  let exc := fun z => d.listedException==z && limited d
  let t := metTest
  let corpus := exc .corpusByStandardOrCurrentIncomeShare
  let accumulate := exc .distributeOrAccumulateForCurrentPerson
  let short := exc .qualifyingMinorOrDisabled
  let both := allowedTrustees d && 2*d.relatedAndSubservient≤d.numberOfTrustees
  [x.amount (enjoyment d),t (limited d),t (exc .unusedSupport),t (exc .remoteUntilEvent),
   t (exc .qualifyingWill),t (exc .irrevocableCharity),t corpus,t (corpus && x.corpusStandard),
   t (corpus && !x.corpusStandard),t d.canAddBeneficiariesBeyondAfterbornException,
   t accumulate,t (accumulate && x.accumulationForCurrentBeneficiaryAtDeath),
   t (accumulate && !x.accumulationForCurrentBeneficiaryAtDeath),t d.canAddBeneficiariesBeyondAfterbornException,
   t short,t (short && x.legalDisability),t (short && x.minorAge<21),t short,t (exc .principalAccounting),
   t both,t (both && !x.trusteeCorpusPower),t (both && x.trusteeCorpusPower),
   t d.canAddBeneficiariesBeyondAfterbornException,
   t (allowedTrustees d && !d.spouseLivingWithGrantor && d.onlyIncomeWithAscertainableExternalStandard)]

def tests675 (x : OwnerInstrument) : List EstimateLine :=
  let a := x.powers.admin
  [x.amount (managerial a),x.amount a.underpricedWithoutAdverseConsent,
   x.amount (a.canBorrowOnInadequateInterestOrSecurity && !a.lendingAnyPersonByAnotherTrustee),
   x.amount (a.grantorOrSpouseLoanOutstandingAtYearStart && !a.adequateInterestAndSecurityIndependentLender),
   x.amount (a.nonfiduciaryNoFiduciaryApproval && a.significantVotingOrInvestmentControlOrSubstitution)]

def tests676 (x : OwnerInstrument) :=
  [x.amount (revest x.powers),metTest x.powers.revestOnlyAfterExemptRemoteEventStillFuture]
def tests677 (x : OwnerInstrument) : List EstimateLine :=
  let p := x.powers
  let toFamily := p.benefitsGrantorOrSpouseWithoutAdverseConsent && benefit p
  [x.amount (benefit p),x.amount (toFamily && !x.futureIncome),x.amount (toFamily && x.futureIncome),
   x.amount (p.eligiblePolicyPremiumWithoutAdverseConsent && benefit p),
   metTest p.incomeOnlyAfterExemptRemoteEventStillFuture,
   baseLine x.split.isSome (min p.interest p.currentSupportOfAnotherActuallyPaid) ++
     baseLine (x.grantorSupportOutOfCorpus>0) x.grantorSupportOutOfCorpus]
def tests678 (x : OwnerInstrument) : List EstimateLine :=
  let other := x.base.otherCanVestAloneOrRetainsAfterRelease
  [knownDollars (x.split.map (·.otherIncomePower)) ++
       missingEstimate x.split.isNone "Establish portion, permissible powers and current US inclusion.",
   metTest (other && !x.otherRetainedAfterRelease),metTest (other && x.otherRetainedAfterRelease),
   x.amount other,baseLine x.otherOnlySupportAsTrustee x.otherSupportFromIncome ++
     baseLine x.otherOnlySupportAsTrustee x.otherSupportFromCorpus,
   metTest x.otherDisclaimed,taxLine other "Coordinate deemed distributions under §661(d)."]
end OwnerInstrument

def holderExample (value : Nat) : OwnerInstrument :=
  {base:=interested value,consent:=⟨false,false,true,false⟩}

def holderAmounts (x : OwnerInstrument) :=
  x.split.map (fun v => (v.grantorOrTransferor,v.otherIncomePower,v.separateTrust))

theorem reversion_beats_third_party_income_power :
    holderAmounts (holderExample 5000)=some (0,40000,0) ∧
    holderAmounts (holderExample 5001)=some (40000,0,0) ∧
    holderAmounts {holderExample 5000 with otherOnlySupportAsTrustee:=true,
                                              otherSupportFromIncome:=9000}=some (0,9000,31000) ∧
    holderAmounts {holderExample 5000 with overseas:=some (becameAmerican 1)}=some (40000,0,0) :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
