import TaxLaw.OriginsInCalifornia
namespace TaxLaw.CarryLaw
open Lean
open Loss
/-- The special period in §§17276.22 and 24416.22 is the baseline
    before extensions. Earlier losses fall outside this rule. -/
def since08 (n : Nat) : Option (Nat × Nat) :=
 if 2008≤n then some (if 2013≤n && n<2019 then 2 else 0,20) else none
theorem not_perpetual (n : Nat) (v : Nat × Nat) :
 since08 n=some v ↔ n≥2008 ∧ v.2=20 ∧
 ((2013≤n ∧ n≤2018 ∧ v.1=2) ∨ ((n<2013 ∨ n>2018) ∧ v.1=0)) := by
 cases v;simp [since08];grind

structure WindowCA where
 year : Nat
 ordinalOfNewFirm : Nat
 insolvencyExceptionConfirmed : Bool
 target : Nat
 entireLoss : Nat
 unused : Nat
 waived : Bool
 deriving ToJson,FromJson,Repr
def stateLimits (x : WindowCA) :=
 (caPeriod x.year x.ordinalOfNewFirm x.insolvencyExceptionConfirmed,
  min x.unused (californiaBack x.year x.target x.entireLoss x.waived))
def PermittedYears (x : WindowCA) (v : Nat × Nat) :=
 let n:=x.year
 let i:=x.ordinalOfNewFirm
 v.1=(if n<1987 then 0 else if n≤1993 ∧ x.insolvencyExceptionConfirmed then 10
       else if n<2000 then if n≥1994 ∧ 1≤i ∧ i≤3 then 9-i else 5
       else if n<2008 then 10 else 20) ∧
 v.2=(if ¬x.waived ∧ 2013≤n ∧ n≤2018 ∧ 2011≤x.target ∧ x.target<n ∧ n≤x.target+2
       then min x.unused ((x.entireLoss*(if n=2013 then 50 else if n=2014 then 75 else 100)+50)/100)
       else 0)
theorem not_cares (x : WindowCA) (v : Nat × Nat) :
 some (stateLimits x)=some v ↔ PermittedYears x v := by
 have days:caPeriod x.year x.ordinalOfNewFirm x.insolvencyExceptionConfirmed =
    (if x.year<1987 then 0 else if x.year≤1993 ∧ x.insolvencyExceptionConfirmed then 10
    else if x.year<2000 then if x.year≥1994 ∧ 1≤x.ordinalOfNewFirm ∧ x.ordinalOfNewFirm≤3
    then 9-x.ordinalOfNewFirm else 5 else if x.year<2008 then 10 else 20):=by
      unfold caPeriod;grind
 cases v
 simp only [stateLimits,Option.some.injEq,Prod.mk.injEq,PermittedYears,days,californiaBack,caBackPercent]
 grind
-- Amount of qualified business loss after §§465 and 469.
-- The pre-amendment (b)(5) refers to (b)(2)(B)(i) and (b)(3).
-- Current (b)(6) still cites those paragraphs, but current
-- (b)(2) no longer has that subparagraph. Do not auto-renumber.
structure Firms where
 year : Nat
 loss : Nat
 fromNew : Nat
 fromSmallNotNew : Nat
 moreThanOneQualifying : Bool
 after465And469 : Bool
 deriving Repr,ToJson,FromJson
structure Classes where
 newFull : Nat
 smallFull : Nat
 generalFirst : Nat
 generalRate : Nat
 deriving DecidableEq,ToJson,FromJson,Repr
def tableOK (oldText : Bool) (x : Firms) :=
 x.year≥1987 && x.after465And469 &&
 (x.year≥1994 || x.fromNew+x.fromSmallNotNew==0) &&
 (x.moreThanOneQualifying || x.fromNew==0 || x.fromSmallNotNew==0) &&
 (oldText || !x.moreThanOneQualifying)
def splitFirms (oldText : Bool) (x : Firms) : Option Classes :=
 if !tableOK oldText x then none else
 let a:=min x.loss x.fromNew
 let b:=min (x.loss-a) x.fromSmallNotNew
 some ⟨a,b,((x.loss-a-b)*rate x.year+50)/100,rate x.year⟩
def BusinessShares (x : Firms) (v : Classes) :=
 v.newFull=min x.loss x.fromNew ∧
 v.smallFull=min (x.loss-v.newFull) x.fromSmallNotNew ∧
 v.generalRate=(if x.year<2000 then 50 else if x.year≤2001 then 55 else if x.year≤2003 then 60 else 100) ∧
 v.generalFirst=((x.loss-v.newFull-v.smallFull)*v.generalRate+50)/100
theorem new_then_small (oldText : Bool) (x : Firms) (v : Classes) :
 splitFirms oldText x=some v ↔ tableOK oldText x ∧ BusinessShares x v := by
 by_cases ok:tableOK oldText x=true
 · have g:1987≤x.year:=by simp [tableOK] at ok;grind
   have r:rate x.year=(if x.year<2000 then 50 else if x.year≤2001 then 55 else if x.year≤2003 then 60 else 100):=by
    unfold rate;grind
   cases v; simp [splitFirms,ok,BusinessShares,←r];grind
 · simp [splitFirms,ok]
def reducedBeforeFull (x : Classes × Nat) :=
 byKind ⟨x.1.newFull+x.1.smallFull,x.1.generalFirst,x.2⟩
theorem less_before_full (x : Classes × Nat) (v : Nat × Nat) :
 some (reducedBeforeFull x)=some v ↔ v.1≤x.1.generalFirst ∧ v.2≤x.1.newFull+x.1.smallFull ∧
    v.1+v.2=min (x.1.newFull+x.1.smallFull+x.1.generalFirst) x.2 ∧
    (v.2>0 → v.1=x.1.generalFirst) := farm_after_trade _ _
-- Statutory regulatory authority and reclassification discretion.
-- Test the actual PRINTED paragraph number, not the subject name.
def powerOfFTB (x : Nat × Bool × Nat × Bool) :=
 (true,x.2.1 && (x.1==2 || x.1==3),x.2.2.1≥2000 && !x.2.2.2)
theorem may_reclassify (x : Nat × Bool × Nat × Bool) (a : Bool × Bool × Bool) :
 some (powerOfFTB x)=some a ↔ a.1=true ∧ (a.2.1 ↔ x.2.1 ∧ (x.1=2 ∨ x.1=3)) ∧
 (a.2.2 ↔ 2000≤x.2.2.1 ∧ ¬x.2.2.2) := by
 obtain ⟨u,v,w⟩:=a;simp [powerOfFTB];grind
def competing : Firms := ⟨1999,80000,50000,43000,true,true⟩
theorem require_interpretation (x : Firms) (many : x.moreThanOneQualifying) :
 splitFirms false x=none := by simp [splitFirms,tableOK,many]
end TaxLaw.CarryLaw
