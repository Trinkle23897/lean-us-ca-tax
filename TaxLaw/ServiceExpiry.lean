import TaxLaw.DieselVendor
import TaxLaw.SellerDefense
namespace TaxLaw.ExciseAssessment
open SourceReading Procedure Merchants Lean
inductive Basis where
 | due | twentyFifth | month | monthReturn | second
 deriving Repr,DecidableEq,ToJson,FromJson
structure ServedOn where
 periodEnd : Date
 statutoryDue : Date
 returnFiled : Option Date
 fraudOrIntentToEvade : Bool
 service : Date
 deriving Repr,ToJson,FromJson
def origin (mode : Basis) (s : ServedOn) : Date :=
 match mode with
 | .due => s.statutoryDue
 | .twentyFifth => if s.returnFiled.isNone then s.statutoryDue else following s.periodEnd 25
 | .month => monthEndAfter s.periodEnd 1
 | .monthReturn => if s.returnFiled.isNone then s.statutoryDue else monthEndAfter s.periodEnd 1
 | .second => monthEndAfter s.periodEnd 2
def serveThrough (mode : Basis) (s : ServedOn) : Option Date :=
 if s.fraudOrIntentToEvade then none
 else match s.returnFiled with
 | none => some (months (origin mode s) 96)
 | some d => some (later (months (origin mode s) 36) (some (months d 36)))
theorem missing_not_forever (mode : Basis) (s : ServedOn)
 (hf : s.fraudOrIntentToEvade = false) (absent : s.returnFiled = none) :
 serveThrough mode s = some (months (origin mode s) 96) := by simp [serveThrough,hf,absent]
theorem late_filing_floor (mode : Basis) (s : ServedOn) (d endAt : Date)
 (hf : s.fraudOrIntentToEvade = false) (present : s.returnFiled = some d)
 (h : serveThrough mode s = some endAt) : (months d 36).stamp ≤ endAt.stamp := by
 simp [serveThrough,hf,present] at h
 subst endAt
 exact ExciseReimbursement.second_le_later _ _
def extendBefore (oldEnd consent newEnd : Date) (written : Bool) :=
 if written && consent.stamp < oldEnd.stamp && oldEnd.stamp < newEnd.stamp then newEnd else oldEnd
theorem no_backdating (oldEnd consent newEnd : Date) (signed : Bool)
 (h : oldEnd.stamp ≤ consent.stamp) : extendBefore oldEnd consent newEnd signed = oldEnd := by
 simp [extendBefore,Nat.not_lt_of_ge h]
def hazardous (s : ServedOn) (knowing : Bool) (specialSamePeriodSite : Option (Date × Option Date)) :=
 match specialSamePeriodSite with
 | some (finalCDTFA,finalJudicial) => some (California.Statute.plusDays 90 (later finalCDTFA finalJudicial))
 | none => serveThrough .due {s with fraudOrIntentToEvade := knowing || s.fraudOrIntentToEvade}
structure TimeBar where
 throughNormal : Option Date
 servedTooLateOrdinarily : Bool
 deriving DecidableEq,ToJson,Repr
def reach (mode : Basis) (s : ServedOn) : TimeBar :=
 let exp := serveThrough mode s
 ⟨exp, exp.any (fun d => d.stamp < s.service.stamp)⟩
structure SurchargeWindow where
 electric : TimeBar
 phone : TimeBar
 deriving DecidableEq,ToJson,Repr
def compareBoth (s : ServedOn) : Except String SurchargeWindow :=
 if !s.periodEnd.valid || !s.statutoryDue.valid || !s.service.valid ||
    s.periodEnd != monthEndAfter s.periodEnd 0 || s.periodEnd.month % 3 != 0 ||
    s.service.stamp < s.statutoryDue.stamp ||
    s.returnFiled.any (fun d => !d.valid || s.service.stamp < d.stamp)
 then .error "Confirm quarter, timely service facts and period dates. Other waivers and statutory suspensions are separate."
 else .ok ⟨reach .month s,reach .second s⟩
def electricity (late fraud : Bool) : ServedOn :=
 ⟨⟨2022,3,31⟩,⟨2022,5,31⟩,some (if late then ⟨2022,6,7⟩ else ⟨2022,4,14⟩),fraud,⟨2025,5,13⟩⟩
def innocentPartner (covered : Bool) (s : Spouse) :=
 if !covered || s.resJudicata || s.filed.stamp > (spouseLast s).stamp ||
   !s.inequitableConsideringBenefitAndAllFacts then ("neither",0)
 else if s.coveredUnderstatementOrReportedUnpaid && s.attributableToOtherUnder6456be &&
   !s.knewOrPrudentPersonWould then ("must",s.taxAndAdditionsAttributable)
 else ("may",s.taxAndAdditionsAttributable)
theorem res_judicata_blocks (covered : Bool) (s : Spouse) (h : s.resJudicata) :
 (innocentPartner covered s).2 = 0 := by simp [innocentPartner,h]
def notice_38417 : Article "CA:38417" :=
  ⟨onFacts (reach .month)⟩
def notice_40077 : Article "CA:40077" :=
  ⟨notice_38417.rule⟩
def notice_41076 : Article "CA:41076" :=
  ⟨onFacts (reach .second)⟩
def notice_45202 : Article "CA:45202" :=
  ⟨onFacts (reach .due)⟩
def notice_46203 : Article "CA:46203" :=
  ⟨onFacts (reach .twentyFifth)⟩
def notice_50113_1 : Article "CA:50113.1" :=
  ⟨notice_45202.rule⟩
def notice_55062 : Article "CA:55062" :=
  ⟨notice_45202.rule⟩
def notice_60315 : Article "CA:60315" :=
  ⟨onFacts (reach .monthReturn)⟩
def notice_7675 : Article "CA:7675" :=
  ⟨notice_60315.rule⟩
def notice_30207 : Article "CA:30207" :=
  ⟨notice_46203.rule⟩
def notice_8782 : Article "CA:8782" :=
  ⟨notice_38417.rule⟩
def notice_32272 : Article "CA:32272" :=
  ⟨notice_45202.rule⟩
def waste_43202 : Article "CA:43202" :=
  ⟨onFacts (fun q : ServedOn × Bool × Option (Date × Option Date) =>
    let (x,prohibitedMisinformation,crossover) := q
    hazardous x prohibitedMisinformation crossover)⟩
def written_32273 : Article "CA:32273" :=
  ⟨onFacts (fun q : Date × Date × Date × Bool =>
    let (original,agreed,replacement,wasWritten) := q
    extendBefore original agreed replacement wasWritten)⟩
def written_40079 : Article "CA:40079" :=
  ⟨written_32273.rule⟩
def written_41078 : Article "CA:41078" :=
  ⟨written_32273.rule⟩
def written_45203 : Article "CA:45203" :=
  ⟨written_32273.rule⟩
def written_46205 : Article "CA:46205" :=
  ⟨written_32273.rule⟩
def written_50113_2 : Article "CA:50113.2" :=
  ⟨written_32273.rule⟩
def written_55064 : Article "CA:55064" :=
  ⟨written_32273.rule⟩
def written_60317 : Article "CA:60317" :=
  ⟨written_32273.rule⟩
def written_7676 : Article "CA:7676" :=
  ⟨written_32273.rule⟩
def spouses_30285 : Article "CA:30285" :=
  ⟨onFacts (fun q : Bool × Spouse =>
    let (spouseOrRdp,s) := q
    innocentPartner spouseOrRdp s)⟩
def spouses_32258 : Article "CA:32258" :=
  ⟨spouses_30285.rule⟩
def spouses_38454_5 : Article "CA:38454.5" :=
  ⟨spouses_30285.rule⟩
def spouses_40105 : Article "CA:40105" :=
  ⟨spouses_30285.rule⟩
def spouses_41099 : Article "CA:41099" :=
  ⟨spouses_30285.rule⟩
def spouses_43159_1 : Article "CA:43159.1" :=
  ⟨onFacts (fun q : Bool × Bool × Spouse =>
    let (partner,occupationalLead105310,s) := q
    innocentPartner (partner && !occupationalLead105310) s)⟩
def spouses_43159_2 : Article "CA:43159.2" :=
  ⟨onFacts (fun q : Bool × Bool × Spouse =>
    let (partner,occupationalLead105310,s) := q
    innocentPartner (partner && occupationalLead105310) s)⟩
def spouses_45158 : Article "CA:45158" :=
  ⟨spouses_30285.rule⟩
def spouses_46159 : Article "CA:46159" :=
  ⟨spouses_30285.rule⟩
def spouses_50112_6 : Article "CA:50112.6" :=
  ⟨spouses_30285.rule⟩
def spouses_55045_1 : Article "CA:55045.1" :=
  ⟨spouses_30285.rule⟩
def spouses_60210_5 : Article "CA:60210.5" :=
  ⟨spouses_30285.rule⟩
def spouses_7657_5 : Article "CA:7657.5" :=
  ⟨spouses_30285.rule⟩
def spouses_8880 : Article "CA:8880" :=
  ⟨spouses_30285.rule⟩
end TaxLaw.ExciseAssessment
