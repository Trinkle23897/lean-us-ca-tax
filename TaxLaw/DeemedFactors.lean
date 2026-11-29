import TaxLaw.CountyFactor
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
inductive Basis where
  | other | deemed | correctPriorForNew | adjust2001WithoutAuditTimeBar | correctArticleThreeOnly
  deriving Repr,ToJson,DecidableEq
def fallback (year start through : Nat) : Basis :=
  if year < start then .other else if year ≤ through then .deemed else .correctPriorForNew
def sanBenito (yr : Nat) := if yr == 2001 then Basis.adjust2001WithoutAuditTimeBar else fallback yr 0 2000
structure Audit where
  county : String
  targetYear : Nat
  namedFireDistrict : Bool
  article3Error : Bool
  matchingOld12468Audit : Option Date
  deriving Repr,ToJson,FromJson
def oldFinding (x : Audit) :=
  x.matchingOld12468Audit.any (fun d => 19930701 ≤ d.stamp && d.stamp ≤ 20010630)
def locality (x : Audit) := match x.county with
  | "Riverside" => fallback x.targetYear 0 1999
  | "San Benito" => sanBenito x.targetYear
  | "Plumas" => fallback x.targetYear 0 1993
  | "Santa Clara" => if x.targetYear ≥ 1997 then .correctPriorForNew
     else if x.namedFireDistrict && x.targetYear ≥ 1988 then
       (if x.article3Error then .correctArticleThreeOnly else .deemed) else .other
  | "Santa Barbara" => if x.namedFireDistrict then fallback x.targetYear 1993 1996 else .other
  | _ => .other
def atPlace (name : String) := direct (fun x : Audit => x.county == name && locality x != .other) locality
def riverside : Article "CA:96.19" := ⟨atPlace "Riverside"⟩
def benito : Article "CA:96.24" := ⟨atPlace "San Benito"⟩
def plumas : Article "CA:96.25" := ⟨atPlace "Plumas"⟩
def clara : Article "CA:96.27" := ⟨atPlace "Santa Clara"⟩
def barbara : Article "CA:96.52" := ⟨atPlace "Santa Barbara"⟩
def oldReport : Article "CA:96.81" := ⟨direct oldFinding (fun x => fallback x.targetYear 0 2000)⟩

structure Correction where
  finding : Audit
  requiresChangeAndBackAllocation : Bool
  auditStartOrDiscovery : Date
  determinationFiscalYear : Nat
  currentLevyAtOnePercentOriginalSecured : Nat
  misallocated : Nat
  forERAFOrEducation : Bool
  negotiatedPeriod : Bool
  deriving Repr,ToJson,FromJson
structure Corrected where
  localBasis : Basis
  oldAuditBasis : Basis
  ceilingBackDollars : Option Nat
  equalInstallmentsWithinThreeYears : Bool
  newMethodFromFiscalYear : Option Nat
  deriving Repr,ToJson,DecidableEq
def ceilingBack (x : Correction) := min x.misallocated (x.currentLevyAtOnePercentOriginalSecured/100)
def applyAudit (x : Correction) : Except String Corrected := do
  let localRule := locality x.finding
  let dateRule := if oldFinding x.finding then fallback x.finding.targetYear 0 2000 else .other
  let adjusted := x.requiresChangeAndBackAllocation && localRule != .deemed && dateRule != .deemed &&
     (localRule == .adjust2001WithoutAuditTimeBar || x.auditStartOrDiscovery.stamp ≥ 20010701)
  if !x.auditStartOrDiscovery.valid || x.finding.matchingOld12468Audit.any (fun d => !d.valid) ||
    (localRule != .other && dateRule != .other && localRule != dateRule) ||
    x.finding.targetYear ≥ x.determinationFiscalYear || x.currentLevyAtOnePercentOriginalSecured%100 != 0 ||
    (x.negotiatedPeriod && !x.forERAFOrEducation) then throw "Review locality, protected years, shared multi-year ceiling and negotiated allocation."
  return ⟨localRule,dateRule,if adjusted then some (ceilingBack x) else none,
    adjusted && !x.negotiatedPeriod,if adjusted then some (x.determinationFiscalYear+1) else none⟩
theorem limited_recovery (x : Correction) : 100*ceilingBack x ≤ x.currentLevyAtOnePercentOriginalSecured ∧
    ceilingBack x ≤ x.misallocated := by unfold ceilingBack; omega
def correctRoll (before : Bool) : Correction :=
  ⟨⟨"Riverside",if before then 1999 else 2000,false,false,none⟩,true,⟨2002,7,1⟩,2002,2100000,150000,false,false⟩
end TaxLaw.Allot
