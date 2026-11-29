import TaxLaw.AmountReplaced
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
structure ReplacementNotice where
 election : Bool
 gainYearDeficiencyFromConversion : Bool
 validNoticeOfReplacementOrIntent : Date
 ordinaryExpiry : Date
 deriving Repr,ToJson,FromJson
def byNotice (ca : Bool) (p : ReplacementNotice) :=
 Disposition.floorOnAssessment ca ⟨p.election,p.validNoticeOfReplacementOrIntent⟩
def noticeOK (ca : Bool) (p : ReplacementNotice) :=
 p.validNoticeOfReplacementOrIntent.valid && p.ordinaryExpiry.valid && (byNotice ca p).valid
/-- The notice and applicable general statute are inputs. Output
    is a lower bound, not authority over other adjustments. -/
def expiry (ca : Bool) (p : ReplacementNotice) :=
 if noticeOK ca p then
   some (if p.election && p.gainYearDeficiencyFromConversion then
     max p.ordinaryExpiry.stamp (byNotice ca p).stamp else p.ordinaryExpiry.stamp)
 else none
theorem add_time_only (ca : Bool) (p : ReplacementNotice) (v : Nat) :
 expiry ca p=some v ↔ noticeOK ca p ∧ p.ordinaryExpiry.stamp≤v ∧
 (v>p.ordinaryExpiry.stamp ↔ p.election ∧ p.gainYearDeficiencyFromConversion ∧
   (ISO.afterMonths p.validNoticeOfReplacementOrIntent (if ca then 48 else 36)).stamp>p.ordinaryExpiry.stamp) ∧
 (v>p.ordinaryExpiry.stamp → v=(byNotice ca p).stamp) := by
 simp [expiry,byNotice,Disposition.floorOnAssessment];grind
structure EarlierAssessment where
 fromValidElection : Bool
 purchased : Date
 earlierYearEnd : Date
 lastGainYearBegins : Date
 assessmentOn : Date
 lastYearAssessableThrough : Date
 deriving Repr,ToJson,FromJson
def completeDates (p : EarlierAssessment) :=
 [p.purchased,p.earlierYearEnd,p.lastGainYearBegins,p.assessmentOn,p.lastYearAssessableThrough].all Date.valid
def additionalAuthority (p : EarlierAssessment) :=
 if completeDates p then
   some (p.fromValidElection && max p.purchased.stamp p.earlierYearEnd.stamp<p.lastGainYearBegins.stamp &&
         p.assessmentOn.stamp≤p.lastYearAssessableThrough.stamp)
 else none
theorem earlier_year_right (p : EarlierAssessment) (v : Bool) :
 additionalAuthority p=some v ↔ completeDates p ∧
 (v=true ↔ p.fromValidElection ∧ p.purchased.stamp<p.lastGainYearBegins.stamp ∧
    p.earlierYearEnd.stamp<p.lastGainYearBegins.stamp ∧ p.assessmentOn.stamp≤p.lastYearAssessableThrough.stamp) := by
 simp [additionalAuthority];grind
def lastNotice : ReplacementNotice := ⟨true,true,⟨2028,1,31⟩,⟨2031,4,15⟩⟩
def initialYear : EarlierAssessment :=
 ⟨true,⟨2026,12,31⟩,⟨2025,12,31⟩,⟨2027,1,1⟩,⟨2031,4,10⟩,⟨2031,4,10⟩⟩
theorem late_return :
 expiry false lastNotice=some 20310415 ∧ expiry true lastNotice=some 20320131 ∧
 additionalAuthority initialYear=some true ∧
 additionalAuthority {initialYear with purchased:=initialYear.lastGainYearBegins}=some false := by decide +kernel
end TaxLaw.ReplacementLaw
