import TaxLaw.LocalOmittedProperty
import TaxLaw.LocalRoll
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure LocalAssessee where
  taxableInCounty : Bool
  stateAssessed : Bool
  secured : Bool
  lienDateParty : Bool
  ensuingFiscalParty : Bool
  leased : Bool
  assessedJointly : Bool
  describedOnRoll : Bool
  wantsInsertion : Bool
  certifiedOwnership : Bool
  certifiedSecurity : Bool
  possessesUnderPerjury : Bool
  declaresAdversePerfectionIntent : Bool
  realty : Bool
  wrongOwnerName : Bool
  reasonablyAscertainable : Bool
  deriving Repr, ToJson, FromJson
def nameEntryRows (src : String) (x : LocalAssessee) : Plan RegionalEffect :=
  let assessed := x.taxableInCounty && !x.stateAssessed
  let jointly := assessed && !x.secured && x.leased
  let adverse := x.possessesUnderPerjury && x.declaresAdversePerfectionIntent
  let claimant := x.certifiedOwnership || x.certifiedSecurity || adverse
  match src with
  | "405" => ⟨src,[regionalRow (assessed && x.lienDateParty) "Assess annually to owner, claimant, possessor or controller at lien.",
      regionalRow (assessed && x.secured && x.ensuingFiscalParty) "May use ensuing fiscal year's party.",
      regionalRow jointly "May assess jointly.",regionalRow (jointly && x.assessedJointly) "Mail notices and bills to lessee and lessor at latest known addresses."]⟩
  | "610" => ⟨src,[regionalRow x.describedOnRoll "May omit second land description." ++
      regionalRow (x.realty && claimant && x.wantsInsertion) "Claimant entitled to appear with assessee.",
      parcelTest claimant,parcelTest x.certifiedOwnership,parcelTest x.certifiedSecurity,parcelTest adverse]⟩
  | _ => ⟨src,[regionalRow (x.realty && x.wrongOwnerName) "Assessment and tax purchaser deed valid despite naming mistake.",
      regionalRow (!x.secured && x.wrongOwnerName && x.reasonablyAscertainable) "Assessment and sale valid despite naming mistake."]⟩
def dualName : LocalAssessee := ⟨true,false,false,true,true,true,true,true,true,false,true,false,false,true,true,true⟩
structure LocalRollEntry where
  nameAddressKnown : Bool
  land : Nat
  improvementsOfLandowner : Nat
  improvementsOfOthers : Nat
  possessory : Nat
  tangiblePersonal : Nat
  exemptions : Nat
  deriving Repr, ToJson, FromJson
def taxableRollSum (x : LocalRollEntry) :=
  x.land+x.improvementsOfLandowner+x.improvementsOfOthers+x.possessory+x.tangiblePersonal-x.exemptions
def rollContentRows (src : String) (x : LocalRollEntry) : Plan RegionalEffect :=
  let showField := regionalRow true
  let showValue := regionalAmount true
  ⟨src,[showField "Enter required local roll fields.",
    regionalRow x.nameAddressKnown "Name and address. Email records optional.",
    showField "Legal land description.",showField "Identify possessory interests.",
    showField "Include personalty. Incomplete detail does not invalidate.",
    showValue x.land,showValue (x.improvementsOfLandowner+x.improvementsOfOthers),
    showValue x.improvementsOfOthers,showValue x.possessory,showValue x.tangiblePersonal,
    showField "Revenue district by piece.",showValue (taxableRollSum x),showField "Additional BOE requirements."]⟩
def jointParcelRows (src : String) (x : CountyMarket.Joined) : Plan RegionalEffect :=
  let p := CountyMarket.combination x
  ⟨src,[regionalRow p.defaultSeparate "Assess each district part separately by default.",
    regionalRow p.joinToHighestAssessed "May combine parcel with contiguous parcel of greatest assessed value.",
    regionalRow p.joinSmallestToLargest "May combine smallest with largest contiguous parcel."]⟩
def rollCompletionRows (src : String) (year : Nat) : Plan RegionalEffect :=
  ⟨src,[dueOn true ⟨year,7,1⟩ ++ regionalRow true "Finish local roll and subscribe prescribed oath.",
    regionalRow true "Swear diligent inquiry since lien date, lawful valuation, compliance and impartial single assessments.",
    regionalRow true "Failure to subscribe any affidavit leaves assessment valid.",regionalRow true "May require similar deputy affidavits."]⟩
structure DistrictRollRequest where
  lien : Date
  writtenForCertifiedLocalPortion : Option Date
  assessedByCounty : Bool
  cityLightWaterOrIrrigation : Bool
  other2131District : Bool
  firstClassCounty : Bool
  authorizedDistrictOrTaxRepresentative : Bool
  deriving Repr, ToJson, FromJson
def rollCopyRows (src : String) (x : DistrictRollRequest) : Plan RegionalEffect :=
  let timely := x.assessedByCounty && x.writtenForCertifiedLocalPortion.any (fun d => d.stamp≤x.lien.stamp)
  let late := x.firstClassCounty && x.cityLightWaterOrIrrigation
  let ordinary := timely && !late && (x.cityLightWaterOrIrrigation || x.other2131District)
  ⟨src,[dueOn ordinary ⟨x.lien.year,7,1⟩ ++
    regionalRow x.authorizedDistrictOrTaxRepresentative "Allow secured roll inspection during office hours.",
    dueOn (timely && late) (nthMondayOnRoll x.lien.year 8 3)]⟩
inductive NoticeScope where | increases | allSecuredRealty | allRolls
  deriving Repr, DecidableEq, ToJson, FromJson
structure RollIncrease where
  completed : Date
  policy : NoticeScope
  assessedItem : CountyMarket.Kind
  priorSecured : Bool
  priorFull : Nat
  full : Nat
  articleXIIIaInflationOnly : Bool
  ratioOnly : Bool
  personalNetOfEffects : Nat
  statement441Required : Bool
  sent619Or621 : Bool
  received619_2 : Bool
  prior51a2 : Bool
  baseValue : Nat
  annualFactors : List (Nat × Nat)
  writtenEmailRequest : Bool
  approvedPublication : Bool
  population1965 : Nat
  adjacentOverFourMillion : Bool
  areas : Nat
  petitionToClerkOnForm : Bool
  addressInProtest : Bool
  paidUnderProtest : Nat
  priorReductionRequest : Bool
  originalTax : Nat
  originalRatePpm : Nat
  equalizedValue : Option Nat
  deriving Repr, ToJson, FromJson
def increaseNotice (x : RollIncrease) : CountyMarket.Roll :=
  let inflation := x.articleXIIIaInflationOnly && x.full>x.priorFull && x.full*100≤x.priorFull*102
  ⟨x.assessedItem,x.priorSecured,decide (x.full>x.priorFull),inflation,x.ratioOnly,
   (x.personalNetOfEffects+99)/100,x.statement441Required,x.sent619Or621,x.received619_2,
   x.petitionToClerkOnForm && x.paidUnderProtest>0,x.priorReductionRequest,x.originalTax,
   decide (x.paidUnderProtest≥x.originalTax),none⟩
def publicationAreas (x : RollIncrease) :=
  x.approvedPublication && x.areas>0 && x.areas≤5 &&
    (x.population1965>4000000 || (x.population1965>1000000 && x.adjacentOverFourMillion))
def revisedProtestBill (x : RollIncrease) : Option Rat := do
  let value ← x.equalizedValue
  guard ((increaseNotice x).taxPaidUnderProtestAndPetitionFiled && CountyMarket.mayProtest (increaseNotice x))
  return (value : Rat)*x.originalRatePpm/1000000
def localIncreaseRows (src : String) (x : RollIncrease) : Plan RegionalEffect :=
  let r := increaseNotice x
  let a := CountyMarket.appeal r
  let applies := x.completed.year≥1999 && !(r.lawfulInflationOnly || r.ratioOnly)
  let single := x.policy == .increases
  let general := !single && (x.policy == .allRolls || x.assessedItem == .realSecured)
  let notify := applies && ((single && a.noticeIncrease) || general)
  let extra := notify && single && x.prior51a2
  let valid := x.annualFactors.all (fun p => p.2>0)
  let inflated := x.annualFactors.foldl (fun (v : Rat) (p : Nat × Nat) => v*p.1/p.2) (x.baseValue : Rat)
  let safe := regionalRow true "Failure to send or receive information does not affect assessment or levy validity."
  match src with
  | "619" => ⟨src,[dueOn notify x.completed,
      regionalRow (notify && single) "Inform of increased secured realty's assessed value.",
      regionalRow (notify && general) "Furnish completed real or real and personal values under selected roll-wide policy.",
      regionalRow notify "Include hearings, filing period, place and how to seek 1607 stipulation.",
      measured (extra && valid) inflated ++ seek (extra && !valid) "Check annual inflation factors.",
      regionalRow notify "Use regular USPS to latest address, subject to 621." ++
        regionalRow (notify && x.writtenEmailRequest) "May accept email substitution.",
      safe,parcelTest r.lawfulInflationOnly,parcelTest r.ratioOnly,startsOn true ⟨1999,1,1⟩]⟩
  | "619.2" => ⟨src,[regionalRow a.optionalPersonalByJuly15 "May notify full and assessed value and ratio under 619 and 619.1." ++
        dueOn a.optionalPersonalByJuly15 ⟨x.completed.year,7,15⟩,
      regionalRow (a.optionalPersonalByJuly15 && !x.received619_2) "May pay under protest and obtain 620 equalization."]⟩
  | "621" => ⟨src,[regionalRow x.approvedPublication "Newspaper, assessor website or combined publication permitted. Use delinquent list newspaper selection and rates." ++
      regionalRow (publicationAreas x) "May rotate complete area listings. Group for notice and practicality. Publish countywide changes and unchanged-property legend annually.",safe]⟩
  | _ =>
    let bill := revisedProtestBill x
    let reduced := (x.originalTax : Rat)-(bill.getD x.originalTax)
    let paid := a.protestRoute && x.paidUnderProtest>0
    ⟨src,[regionalRow a.protestRoute "Pay under protest and petition clerk on board form. No repetition on second installment." ++
      regionalRow (a.protestRoute && x.petitionToClerkOnForm)
        (if x.addressInProtest then "May hear publicly next regular meeting. Notify at protest address."
         else "May hear publicly next regular meeting. Notify at last equalized roll address.") ++
      regionalRow a.mustEqualize "Equalize at next annual meeting.",
      regionalRow bill.isSome "Equalized tax using original rate." ++ measured bill.isSome (bill.getD 0) ++
        regionalRow (reduced>0) "Liable for lesser sum only. Cancel excess." ++ measured (reduced>0) reduced ++
        regionalRow (reduced>0 && r.originalBillPaidInFull) "Refund excess as erroneously collected.",
      regionalRow paid "Agency may impound pending final disposition under Government Code 26906.1."]⟩
def missingEnvelope : RollIncrease :=
  ⟨⟨2025,7,1⟩,.increases,.realSecured,true,10000000,11000000,false,false,120000,false,false,false,true,12000000,
   [(101,100),(102,100)],false,true,1100000,true,4,true,false,110000,false,110000,10000,some 10000150⟩
theorem missing_notice_protest :
    revisedProtestBill missingEnvelope = some (200003/2) ∧
    revisedProtestBill {missingEnvelope with sent619Or621 := true} = none ∧
    publicationAreas {missingEnvelope with population1965 := 1000000} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
