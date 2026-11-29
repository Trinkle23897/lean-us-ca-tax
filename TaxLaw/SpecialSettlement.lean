import TaxLaw.SpecialLiens
namespace TaxLaw.SharedRemedies
open SourceReading Procedure Merchants Lean
def simplifiedLimit (t : Tax) := if t==.alcohol then 500000 else 1150000
def hazardSections (t : Tax) (code : Nat) :=
 t != .hazard || code==105190 || code==105310
structure Petition where
 part : Tax
 asOf : Date
 eligibleCivilDispute : Bool
 hazardSection : Nat
 reductionTaxPenalty : Nat
 usingFullRoute : Bool
 officialsAndSubmissionVerified : Bool
 AGWritingAttached : Bool
 elapsedFull : Option Nat
 voted : Option TraderRights.Vote
 agreementEntered : Bool
 materialFraudOrMisrepresentation : Bool
 deriving Repr,ToJson,FromJson
structure Settlement where
 fitsSimplified : Bool
 approvalAgency : String
 meetsSubmissionRule : Bool
 decision : TraderRights.Action
 publicMinimumMonths : Nat
 finalAndNonappealable : Bool
 deriving Repr,ToJson,DecidableEq
def submission (d : Petition) : Bool :=
 d.eligibleCivilDispute && hazardSections d.part d.hazardSection &&
 d.officialsAndSubmissionVerified &&
 (if d.usingFullRoute then d.elapsedFull.isSome && d.AGWritingAttached
   else d.reductionTaxPenalty≤simplifiedLimit d.part)
def settlement (d : Petition) : Settlement :=
 let fits := decide (d.reductionTaxPenalty≤simplifiedLimit d.part)
 let approval := TraderRights.action (submission d)
   (if d.usingFullRoute then d.elapsedFull else none) d.voted
 let done := TraderRights.granted approval
 let agency := if d.part==.alcohol then
     (if d.usingFullRoute then "Board" else "Executive director and chief counsel jointly")
   else "Department director"
 ⟨fits,agency,submission d,approval,if done && d.reductionTaxPenalty>50000 then 12 else 0,
     done && d.agreementEntered && !d.materialFraudOrMisrepresentation⟩
def settle (d : Petition) : Except String Settlement :=
 if !d.asOf.valid2025 || (!d.usingFullRoute && d.elapsedFull.isSome) then
   .error "Use 2025 and count delay from actual submission of a full recommendation only."
 else .ok (settlement d)
theorem deemed_only_full (d : Petition) (h : (settlement d).decision=.deemed) :
 d.usingFullRoute=true ∧ d.AGWritingAttached=true ∧
 ∃ n, d.elapsedFull=some n ∧ n>45 := by
 have hh := TraderRights.silence_requires_submission _ _ _ h
 unfold submission at hh
 cases w : d.usingFullRoute <;> simp_all
theorem no_secrecy_above (d : Petition) (h : TraderRights.granted (settlement d).decision)
 (n : 50000<d.reductionTaxPenalty) : (settlement d).publicMinimumMonths=12 := by
 unfold settlement at *; dsimp only at *
 simp [h,n]
def disputed_30459_1 : Article "CA:30459.1" :=
  ⟨direct (fun d : Petition => d.part==Tax.tobacco) settle⟩
def disputed_32471 : Article "CA:32471" :=
  ⟨direct (fun d : Petition => d.part==Tax.alcohol) settle⟩
def disputed_40211 : Article "CA:40211" :=
  ⟨direct (fun d : Petition => d.part==Tax.energy) settle⟩
def disputed_41171 : Article "CA:41171" :=
  ⟨direct (fun d : Petition => d.part==Tax.phone) settle⟩
def disputed_43522 : Article "CA:43522" :=
  ⟨direct (fun d : Petition => d.part==Tax.hazard) settle⟩
def disputed_45867 : Article "CA:45867" :=
  ⟨direct (fun d : Petition => d.part==Tax.waste) settle⟩
def disputed_46622 : Article "CA:46622" :=
  ⟨direct (fun d : Petition => d.part==Tax.oil) settle⟩
def disputed_50156_11 : Article "CA:50156.11" :=
  ⟨direct (fun d : Petition => d.part==Tax.tank) settle⟩
def disputed_55332 : Article "CA:55332" :=
  ⟨direct (fun d : Petition => d.part==Tax.feeCollect) settle⟩
def disputed_60636 : Article "CA:60636" :=
  ⟨direct (fun d : Petition => d.part==Tax.diesel) settle⟩
def disputed_9271 : Article "CA:9271" :=
  ⟨direct (fun d : Petition => d.part==Tax.useFuel) settle⟩
def sixThousand (kind : Tax) (days : Option Nat) : Petition :=
 ⟨kind,⟨2025,6,1⟩,true,105190,600000,days.isSome,true,true,days,
   if days.isSome then none else some .approve,false,false⟩
end TaxLaw.SharedRemedies
