import TaxLaw.DividedCharitableInterest

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

namespace DedicationTerms
def bequestLines (x : DedicationTerms) : List EstimateLine :=
  let a := x.who
  let k := a.kind
  let ok := a.allowed false false
  let n := x.deduction false
  let sponsor := a.prohibitedSponsor false
  let art := x.tangibleCopyrightedArtSeparatedOnlyFromCopyright
  let t := metTest
  let reference := fun (i : Nat) (c : String)=>taxLine (x.crossReference==some i) c
  [baseLine true n,t (ok && k== .publicBody),t (ok && k== .corporation),t (ok && (k== .trustOrFund || k== .lodge)),
   t (ok && k== .veterans),t (ok && k== .esop),taxLine x.unexercisedRightTerminatesBeforeDue "Deemed qualified disclaimer.",
   t (ok && x.appointment2041),baseLine ok x.burden,baseLine ok x.transferredAndIncluded,t a.disqualified508dOr4948,
   t (x.dividedWithNoncharity && !x.exception170f3B),t x.qualifiedRemainder,t x.guaranteedOrAnnualUnitrustInterest] ++
  (x.repair.getD (trustChanges 80000)).conditions x.repair.isSome ++
  [t (art && x.relatedUseByPublicOrOperating501c3),t art,t x.relatedUseByPublicOrOperating501c3,t x.relatedUseByPublicOrOperating501c3,
   t (a.daf && a.fund false false),t (a.daf && !sponsor && !a.nonIntegratedTypeIII),t (a.daf && sponsor),
   t (a.daf && a.nonIntegratedTypeIII),t (a.daf && a.acknowledgedExclusiveControl),t x.qualifiedPerpetualRestriction,
   reference 54 "§2032",reference 55 "§501(k)",reference 56 "2 USC §161",reference 57 "10 USC §8622",
   reference 58 "16 USC §191",reference 59 "State Department Basic Authorities Act §25",reference 60 "18 USC §4043",
   reference 61 "31 USC §3113(e)",reference 62 "10 USC §8473",reference 63 "10 USC §8474",
   reference 64 "44 USC §2308",reference 65 "§7871"]

def contributionLines (x : DedicationTerms) : List EstimateLine :=
  let p := x.who
  let k := p.kind
  let nr := x.nonresidentAlienDonor
  let yes := p.allowed true nr
  let a := !nr && yes
  let b := nr && yes
  let q := x.fraction
  let recaptured := q.bind FractionalArtGift.recovery
  let due := recaptured.any (·>0)
  let day := fun (d : Option California.Date)=>quarterDate d.isSome (d.getD ⟨2025,1,1⟩)
  let t := metTest
  let daf := p.daf && !nr
  [baseLine (!nr) (x.deduction true),t (a && k== .publicBody),t (a && (k== .corporation || k== .trustOrFund)),
   t (a && k== .lodge),t (a && k== .veterans),numbers a 501,
   baseLine nr (x.deduction true),t (b && k== .publicBody),t (b && k== .corporation),t (b && k== .trustOrFund),
   t (b && k== .lodge),t (b && k== .veterans),t p.disqualified508dOr4948,t (x.dividedWithNoncharity && !x.exception170f3B),
   t x.qualifiedRemainder,t x.guaranteedOrAnnualUnitrustInterest,
   t (x.tangibleCopyrightedArtSeparatedOnlyFromCopyright && x.relatedUseByPublicOrOperating501c3),
   t (!nr && x.repair.any InterestRepair.permitted),t (x.repair.any InterestRepair.changed),t (daf && p.fund true nr),
   t (daf && !p.prohibitedSponsor true && !p.nonIntegratedTypeIII),t (daf && p.prohibitedSponsor true),
   t (daf && p.nonIntegratedTypeIII),t (daf && p.acknowledgedExclusiveControl),t (!nr && x.qualifiedPerpetualRestriction),
   t (q.any FractionalArtGift.initiallyAllowed),t (q.any (·.allInterestsBeforeInDonor)),t (q.any (·.allInterestsBeforeInDonorAndDonee)),
   t (q.any (·.proportionalRegulation)),knownDollars recaptured ++ baseLine due ((q.map (·.recaptureInterest)).getD 0)
      ++ missingEstimate (q.isSome && recaptured.isNone) "Check dates and follow through the remaining contribution window.",
   day (q.map FractionalArtGift.untilDate),day (q.map fun f=>ISO.afterMonths f.initial 120),day (q.bind (·.death)),
   t (q.any (fun f=> !f.substantialPossessionDuringWindow || !f.relatedUseDuringWindow)),
   t (q.any (·.substantialPossessionDuringWindow)),t (q.any (·.relatedUseDuringWindow)),
   fractionLine due (recaptured.getD 0) 10,day (q.map (·.initial)),
   numbers (x.crossReference==some 38) 501,numbers (x.crossReference==some 39) 2055,numbers (x.crossReference==some 40) 7871]
end DedicationTerms

def artworkAtDeath (day : Nat) : FractionalArtGift :=
  ⟨true,false,false,⟨2018,1,2⟩,some ⟨2025,10,16⟩,⟨2025,12,31⟩,some ⟨2025,10,day⟩,true,true,41000,1200⟩
def fractionalArtwork : DedicationTerms :=
  {bequestReformed 80000 with repair:=none,exception170f3B:=true,fraction:=some (artworkAtDeath 17)}

theorem contribution_by_date_of_death :
    (artworkAtDeath 16).recovery=some 0 ∧ (artworkAtDeath 17).recovery=some 41000 ∧
    ({artworkAtDeath 16 with relatedUseDuringWindow:=false} : FractionalArtGift).recovery=some 41000 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
