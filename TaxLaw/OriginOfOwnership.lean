import TaxLaw.ExemptionComponents
import TaxLaw.FamilyBasis
import TaxLaw.CollegeBasis

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Disposition
deriving instance Repr, ToJson, FromJson for Passed, Valuation, OnDeath, Spousal, ShareOfGiftTax,
  TransferType, Disposition.Contribution, Farm, Securities, Price

inductive FinalEstateValue where
  | acceptedReturn | uncontestedNotice | courtOrAgreement
  deriving BEq, Repr, ToJson, FromJson

structure DeathBasis where
  asset : OnDeath
  saleProceedsPassToDonorInstead : Bool := false
  otherPropertyIsAnnuity : Bool := false
  sourceOfFinal : FinalEstateValue := .acceptedReturn
  deriving Repr, ToJson, FromJson

namespace DeathBasis
def adjusted (x : DeathBasis) :=
  let p := x.asset
  {p with returnedAppreciatedInterest:=p.returnedAppreciatedInterest.map fun (g : Wealth.DonatedBack) =>
    {g with toDonorOrDonorSpouse:=g.toDonorOrDonorSpouse || x.saleProceedsPassToDonorInstead}}

def basis (x : DeathBasis) : Option Nat :=
  let p := x.adjusted
  if !p.death.valid || !p.returnedAppreciatedInterest.all (fun g => g.donated.valid) ||
     !applies1014 p || (x.otherPropertyIsAnnuity &&
       match p.channel with | .otherEstateInclusion .. => true | _ => false) then none
  else some (deathBasis p)

def lines (x : DeathBasis) : List EstimateLine :=
  let p := x.adjusted
  let b := x.basis
  let ok := b.isSome
  let channel := match p.channel with
    | .inheritedIncludingEstate => 1 | .lifetimeIncomeTrust true _ => 2 | .lifetimeIncomeTrust false _ => 3
    | .appointmentByWill _ => 4 | .communitySurvivingHalf _ => 6 | .otherEstateInclusion .. => 9
    | .marital2044 _ => 10 | .notPassed => 0
  let v := match p.valuation with
    | .marketOnDeath => 1 | .alternate2032 _ => 2 | .special2032A _ => 3 | .conservationExcludedPortion => 4
  let oldSecurity := p.foreignPHCSecuritiesWithinB5 && 19370826<p.death.stamp && p.death.stamp<20050101
  let m := fun n => baseLine (ok && v==n && !oldSecurity && !(donorAgain p)) (generalValue p)
  let t := metTest
  let c := fun k => t (ok && channel==k)
  let gift := p.returnedAppreciatedInterest
  let again := ok && donorAgain p
  let finalValue := p.finalValue6018SecretaryCourtOrAgreement
  let capped := ok && p.estateNetLiabilityIncreasedAndNoRegulatoryWaiver
  let source := fun s => t (capped && finalValue.isSome && x.sourceOfFinal==s)
  [knownDollars b,m 1,m 2,m 3,m 4,t ok,c 1,c 2,c 3,c 4,baseLine (ok && oldSecurity) (generalValue p),c 6,
   taxLine true "Former paragraphs repealed.",c 9,t (channel==9 && x.otherPropertyIsAnnuity),
   t oldSecurity,t (channel != 9 && ok),c 10,taxLine p.income691 "Use §691 without §1014 basis.",
   baseLine (ok && p.disc995HypotheticalDividend>0) p.disc995HypotheticalDividend,t again,
   t (gift.any fun g => Wealth.exception1014 p.death {g with toDonorOrDonorSpouse:=true}),
   t (gift.any (·.toDonorOrDonorSpouse)),baseLine again (b.getD 0),t gift.isSome,
   t (gift.any fun g => g.valueOnGift>g.basisOnGift),
   baseLine (again && x.saleProceedsPassToDonorInstead) (b.getD 0),
   t capped,knownDollars (if capped then b else none),knownDollars (if capped then finalValue else none),
   knownDollars (if capped && finalValue.isNone then p.statement6035 else none),
   t capped,t (capped && finalValue.isSome),source .acceptedReturn,source .uncontestedNotice,
   source .courtOrAgreement,taxLine ok "Check exceptions prescribed under §1014(f)."]
end DeathBasis

structure TransferredGift where
  facts : Disposition.Contribution
  taxAllocation : Option ShareOfGiftTax := none
  splittingSpouseAllocation : Option ShareOfGiftTax := none
  deriving Repr, ToJson, FromJson

namespace TransferredGift
def computed (x : TransferredGift) :=
  match x.facts.transfer,x.taxAllocation with
  | .gift old g _,some donor =>
    let total := apportioned donor+(x.splittingSpouseAllocation.map apportioned).getD 0
    {x.facts with transfer:= .gift old g (Savings.rounded total.num.toNat total.den)}
  | _,_ => x.facts

def basis (x : TransferredGift) : Option Wealth.Basis :=
  match giftBasis false x.computed with
  | .equalBasis n => if n<0 then none else some ⟨n.toNat,n.toNat⟩
  | .dual b => some b
  | _ => none

def lines (x : TransferredGift) : List EstimateLine :=
  let p := x.computed
  let facts := match p.transfer with | .gift base amount tax => some (base,amount,tax) | _ => none
  let old := (facts.bind (·.1)).getD 0
  let gift := facts.isSome && p.date>19201231
  let trust := match p.transfer with | .nongiftTrust .. => true | _ => false
  let b := x.basis
  let fund := (facts.map (·.2.2)).getD 0
  let assigned := fun (ok : Bool) => knownDollars (if ok then b.map (·.gain) else none)
  let delta := fun (enabled : Bool) => baseLine (gift && enabled && b.isSome) ((b.map (·.gain)).getD 0-old)
  let newTax := gift && p.date>19761231
  [assigned gift ++ knownDollars (if gift then b.map (·.loss) else none) ++
       missingEstimate (gift && b.isNone) "Determine the prior owner's basis, using the §1015 procedure if needed.",
   assigned (trust && p.date>19201231),assigned (p.date≤19201231),delta (fund>0),delta (p.date≥19580902),
   delta (p.date<19580902 && p.happenedOrRetainedAtGiftTaxRuleEnactment),baseLine gift fund,
   baseLine (gift && x.splittingSpouseAllocation.isSome) fund,delta true,metTest (gift && p.date<19550101),
   delta newTax,baseLine newTax (p.fmv-old),baseLine newTax ((facts.map (·.2.1)).getD 0),
   baseLine newTax (p.fmv-old),assigned (!facts.isSome && !trust)]
end TransferredGift

def formerSpouses (x : Spousal) : List EstimateLine :=
  let yes := spousal x
  let excess := excessDebt x
  let t := metTest
  [baseLine yes excess,t x.currentSpouse,t (yes && x.formerSpouse),t yes,t yes,baseLine yes (treatedGift x).2,
   t (x.formerSpouse && (x.withinYearAfterCessation || x.relatedToCessation)),t x.withinYearAfterCessation,
   t x.relatedToCessation,t x.receivingSpouseNonresidentAlien,baseLine (yes && x.throughTrust) excess,
   baseLine x.throughTrust x.totalLiabilities,baseLine x.throughTrust x.totalAdjustedBasis,
   baseLine (yes && excess>0) (treatedGift x).2]

def inheritedFarm (x : Farm) : List EstimateLine :=
  let ok := x.executorOrCoveredTrusteeToQualifiedHeir && x.election2032A
  [baseLine ok (farm x).1,metTest ok,knownDollars (if ok then (farm x).2 else none)]

def halfUponDeath (portion : Nat) : DeathBasis :=
  {asset:=⟨.communitySurvivingHalf portion,⟨2025,8,1⟩,true,false,.marketOnDeath,40000,110000,
           false,0,0,none,false,none,none⟩}
def unappreciatedGift : TransferredGift := {facts:=⟨20250711,7000,true,.gift (some 12000) 0 0⟩}
def postDivorce : Spousal := ⟨true,false,true,false,true,false,true,100000,85000⟩
def specializedInterest : Farm := ⟨true,true,350000,650000,1000000,920000⟩

theorem tax_basis_of_surviving_half :
    (halfUponDeath 500000).basis=some 110000 ∧ (halfUponDeath 499999).basis=none ∧
    treatedGift postDivorce=(15000,100000) ∧ farm specializedInterest=(80000,some 730000) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
