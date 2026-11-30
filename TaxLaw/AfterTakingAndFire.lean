import TaxLaw.CompanyBusinessTests
import TaxLaw.ChangingTheBaseYear
import TaxLaw.SameCountyPortions
import TaxLaw.SiteRebuild

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California
open ReturnsAndCollectionLaw (resolve)

def afterPublicTaking (q : Title.Displacement) : List Finding :=
  let outcome := resolve (RealEstateLaw.baseRelief "68") (.displaced q)
  let changed := outcome.bind fun t => match t with
    | .publicDisplacement d base _ late => some (d,base,late)
    | _ => none
  let ok := changed.isSome
  let late := changed.any (fun (_,_,old) => old)
  let revise := instructionIf late
  [instructionIf ok "Exclude comparable replacement following California public acquisition, eminent domain or inverse condemnation judgment.",
   centsIf ok (20*Title.substituted q),
   amountIf ok q.adjustedOld,
   centsIf ok (100*q.newCash - 120*q.received),
   dateIf ok q.triggeringEvent ++ instructionIf ok "After March 1, 1975, assessed after June 8, 1982.",
   optionalDate (if ok then some (ISO.afterMonths q.fourYearStart 48) else none) ++ reviewIf outcome.isNone "Verify acquisition or final judgment start, chronology and request.",
   optionalDate (changed.map Prod.fst) ++ instructionIf ok "Supplemental roll ownership event at §68 value instead of §75.10. Expedite relief.",
   revise "Restrict late requests to last four fiscal lien dates. Correct, cancel or refund.",
   revise "Apply §51 inflation.",
   revise "Adjust for subsequent construction."]

structure DisasterAppraisal where
  valid : Bool
  granted : Bool
  years : Nat
  sourceBase : Nat
  priorMarket : Nat
  comparable : Nat
  dissimilar : Nat
  newBaseInCents : Nat
  damageOverHalf : Bool
  declared : Bool

def damagedAndReplaced (reconstruction : Bool) (q : DisasterAppraisal) : List Finding :=
  let ok := q.granted
  let x := q.comparable
  let cap := 120*q.priorMarket
  let extra := 100*x-cap
  let rule := instructionIf true
  [countIf q.valid q.years ++ instructionIf (ok && reconstruction) "Reconstruct on site. Bar competing §69." ++ instructionIf (ok && !reconstruction) "Same-county replacement. Reassess damaged property at full cash value, retain base, deny later §70(c)." ++ instructionIf (q.valid && !ok) "Transfer not granted." ++ reviewIf (!q.valid) "Verify title, dates, loss and construction.",
   centsIf ok q.newBaseInCents,
   rule "Apply ordered market cap and excess tests.",
   amountIf (ok && q.sourceBase <= x && 100*x <= cap) q.sourceBase,
   centsIf (ok && q.sourceBase <= x && extra > 0) (100*q.sourceBase+extra),
   amountIf (ok && x < q.sourceBase) x,
   amountIf q.valid q.priorMarket ++ rule "Assessor values immediately before disaster.",
   rule "Test damage, comparability and declaration separately.",
   instructionIf (reconstruction && q.damageOverHalf) "Physical loss over half pre-disaster improvements." ++ instructionIf (!reconstruction && q.damageOverHalf) "Over half of land or improvements separately including permanent loss of access.",
   rule "Function, size and utility required.",
   rule "Compare present or intended use and legal restrictions.",
   centsIf q.valid cap ++ rule "Comparable size and utility extend through 120 percent of original value.",
   amountIf q.valid q.dissimilar,
   centsIf q.valid extra,
   centsIf ok (extra+100*q.dissimilar) ++ instructionIf (ok && reconstruction) "Dissimilar portion is new construction." ++ instructionIf (ok && !reconstruction) "Dissimilar portion changes ownership.",
   instructionIf q.declared "Governor declared disaster following calamity."]

def afterLocalDisaster (q : Conditional.SameCounty) : List Finding :=
  let b := Conditional.localFile q
  let r := (Conditional.afterFire q).toOption
  let est := (r.bind (·.replacement)).getD (Replacement.estimate b)
  let admitted := r.any (·.section69Grant)
  let evt := q.suffered
  let camp := q.specialDisaster == .camp && est.windowYears == 8
  let gates := Conditional.amendments evt q.acquiredOrCompleted q.acquiredOrCompleted.year
  let rule := instructionIf true
  damagedAndReplaced false ⟨r.isSome,admitted,est.windowYears,q.originalAdjustedBase,Replacement.prior b,
      b.comparableValue,b.dissimilarValue,est.newBaseCents,Realty.victim b.damage,q.governorDeclared⟩ ++
  [instructionIf gates.baseline "Replacement from July 1, 1985.",
   instructionIf gates.chapter1053 "Chapter 1053 applies from 1991–92 to disasters from October 20, 1991.",
   instructionIf gates.chapter317 "Chapter 317 applies from 2003–04 to disasters from July 1, 2003.",
   instructionIf (Conditional.obtainsTitle q.route) "Original owners take title directly, including eligible entity." ++ reviewIf (q.route == .entityInterestOnly) "Entity interests cannot substitute for parcel title. Check §64.",
   countIf (q.specialDisaster == .cedarWithSanDiegoOrdinance) 7 ++ rule "San Diego Cedar Fire ordinance from 2003–04.",
   instructionIf gates.from2012Lien "Commence amendments at 2012–13 lien.",
   dateIf (Replacement.emergencyWindow (ISO.afterMonths evt 60)) (ISO.afterMonths evt 84),
   dateIf (Replacement.emergencyWindow evt) (ISO.afterMonths evt 84),
   instructionIf gates.emergency "COVID deadline extension from 2015–16.",
   rule "Apply emergency-window definitions.",
   rule "From March 4, 2020 to earlier termination or March 4, 2022.",
   rule "Require substantial governor-declared disaster damage.",
   dateIf camp (ISO.afterMonths evt 96),
   instructionIf gates.camp "Camp Fire rule from 2018–19.",
   instructionIf camp "Governor-declared 2018 Camp Fire damage November 1–20."]

def reconstructionAtSite (q : Build.Site) : List Finding :=
  let answer := (Build.rebuildSite q).toOption
  let base := answer.bind (·.baseCents)
  let damage := q.harm
  let extended := Build.withinYears q == 8
  let affected18 := extended && (q.event == .camp || q.event == .woolsey)
  let recent := extended && Build.recent q.event
  let deadline := ISO.afterMonths q.disaster (12*Build.withinYears q)
  let rule := instructionIf true
  damagedAndReplaced true ⟨answer.isSome,base.isSome,Build.withinYears q,q.adjustedBase,
    damage.previousLand+damage.previousBuilding,q.sameUseAndGovernmentRestrictions,q.dissimilar,
    base.getD 0,decide (2*damage.buildingLoss > damage.previousBuilding),damage.eligibleEmergency⟩ ++
  [instructionIf (q.originalOwnersAndSite && !q.received69) "Same original owners. No prior §69.",
   dateIf affected18 deadline,
   rule "Applies from 2018–19.",
   instructionIf affected18 "Camp or Woolsey in November 2018.",
   dateIf recent deadline,
   rule "SB 663 effective October 10, 2025 applies to 2025–26 and later base-year values.",
   instructionIf recent "2024 Mountain or Franklin or specified Palisades, Eaton, Hurst, Lidia, Sunset or Woodley. November 2024 through January 2025.",
   dateIf (q.disaster.stamp >= 20170101) q.disaster]

def municipalTaking (day : Nat) : Title.Displacement :=
  ⟨true,⟨2021,5,31⟩,⟨2025,7,1⟩,true,⟨2024,11,30⟩,⟨2025,6,day⟩,⟨2021,6,1⟩,340000,600000,760000,760000⟩

def landOnlyDestroyed : Build.Site :=
  { (Build.camp 0 720000) with disaster := ⟨2025,1,7⟩, event := .la .eaton }

theorem land_alone_is_enough_to_move_but_insufficient_to_rebuild :
    Realty.victim landOnlyDestroyed.harm = true ∧
    (Build.rebuildSite landOnlyDestroyed).toOption.bind (·.baseCents) = none ∧
    Build.withinYears landOnlyDestroyed = 8 := by decide +kernel

theorem final_days_of_november_differ_for_camp_fire :
    Replacement.sameYears ⟨2018,11,20⟩ .camp = 8 ∧
    Replacement.sameYears ⟨2018,11,21⟩ .camp = 5 ∧
    Build.window 2025 .camp ⟨2018,11,21⟩ = 8 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
