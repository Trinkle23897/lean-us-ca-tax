import TaxLaw.RegulatedTradeBonds
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive TradeLicense where
  | missing | current | canceled | suspended | revoked
  deriving Repr, DecidableEq, ToJson, FromJson
structure TobaccoOffice where
  distributorIncludingCommonCarrier30104 : Bool
  wholesaler : Bool
  plansToEngage : Bool
  onlyAcceptsOrdersOrSellsFromOutsideToCaliforniaConsumers : Bool
  conductingBusinessHere : Bool
  locationInCalifornia : Bool
  corporation : Bool
  applicant : Bool
  completedApplicationReceived : Bool
  requiredSecurityReceived : Bool
  securityAsset : DepositAsset
  issuedToApplicantForLocationAndActivity : Bool
  license : TradeLicense
  heldUnderArticleOne : Bool
  boardSatisfiedOfFutureCompliance : Bool
  collectsUnder30108 : Bool
  deriving Repr, ToJson, FromJson
def tradeOf (distributor : Bool) (q : TobaccoOffice) :=
  if distributor then q.distributorIncludingCommonCarrier30104 else q.wholesaler
def tobaccoMustApply (distributor : Bool) (q : TobaccoOffice) :=
  tradeOf distributor q && (q.plansToEngage || q.conductingBusinessHere) &&
    !(distributor && q.onlyAcceptsOrdersOrSellsFromOutsideToCaliforniaConsumers)
def licenseValidHere (q : TobaccoOffice) :=
  q.license == .current && q.issuedToApplicantForLocationAndActivity
def needsComplianceAssurance (distributor : Bool) (status : TradeLicense) :=
  status == .revoked || (!distributor && status == .suspended)
def eligibleForTradeLicense (distributor : Bool) (q : TobaccoOffice) :=
  tradeOf distributor q && q.applicant && q.completedApplicationReceived &&
    (!distributor || q.requiredSecurityReceived) &&
    (!needsComplianceAssurance distributor q.license || q.boardSatisfiedOfFutureCompliance)
def tradeLicenseOffense (distributor : Bool) (q : TobaccoOffice) :=
  tobaccoMustApply distributor q && q.conductingBusinessHere && !licenseValidHere q
def tobaccoOfficeRows (src : String) (q : TobaccoOffice) : Plan Effect :=
  let distributor := !["30155","30156","30157","30159"].contains src
  let role := if distributor then "distributor" else "wholesaler"
  let applicant := tradeOf distributor q && q.applicant
  let required := tobaccoMustApply distributor q
  let holds := tradeOf distributor q && q.license == .current
  let offender := tradeLicenseOffense distributor q
  ⟨src,match src with
    | "30140" | "30155" =>
      [[clause required False (.instruction ("Apply to the board in its prescribed form for a " ++ role ++ " license.")),
        clause (required && q.conductingBusinessHere) False
          (.instruction ("Apply for and obtain a separate " ++ role ++ " license for each place of business."))]]
    | "30140.1" =>
      [directRow true "Board may adopt regulations licensing a person doing no business in this state.",
       directRow (q.heldUnderArticleOne && q.license == .current)
         "Collect the Part 13 tax, give receipts and pay the board as licensees engaged in business here do."]
    | "30141" =>
      [directRow applicant "Distributor applicant must file security with the board in its prescribed amount and form." ++
       trustTerms src (tradeOf true q && q.requiredSecurityReceived) q.securityAsset]
    | "30156" =>
      [directRow (applicant || holds) "Issuance of the wholesaler license is free of fee and bond."]
    | "30147" | "30157" =>
      [[clause (eligibleForTradeLicense distributor q) False
           (.instruction ("Board must issue the " ++ role ++ " license.")),
        clause (eligibleForTradeLicense distributor q && q.locationInCalifornia) False
           (.instruction "Issue a separate license for each place of business in this state."),
        clause holds False (.instruction "Nontransferable. Display conspicuously at all times at the designated place. Valid only for the designated business there until canceled, suspended or revoked."),
        clause (holds && licenseValidHere q) False (.instruction "This place and activity are covered by the license.")]]
    | "30151" => [directRow (tradeOf true q && q.collectsUnder30108 && !q.heldUnderArticleOne)
         "Register with the board. Give names and addresses of all California agents, locations of all sales or distribution houses, offices and other places of business here, and information requested by the board."]
    | _ =>
      [[clause offender False (.instruction ("Acting without the required effective " ++ role ++ " license is a misdemeanor.")),
        clause (offender && q.corporation) False (.instruction "Each corporate officer is guilty of the misdemeanor.")]]⟩

structure LicenseHearing where
  office : TobaccoOffice
  violatesPartOrBoardRegulations : Bool
  specifiesTimeAndPlace : Bool
  requiresShowingCauseAgainstAction : Bool
  notice : AssessmentDelivery
  hearingHeldOn : Option Date
  deriving Repr, ToJson, FromJson
def licenseHearingFirst (q : LicenseHearing) : Option Date := do
  let physical : Bool := match q.notice.route with | .hand .. | .post .. => true | _ => false
  guard (physical && q.notice.issuer == .board && q.specifiesTimeAndPlace && q.requiresShowingCauseAgainstAction)
  let served ← serviceDayBy "30206" q.notice
  return California.Statute.plusDays 10 served
def disciplineAfterHearing (distributor : Bool) (q : LicenseHearing) :=
  tradeOf distributor q.office && q.violatesPartOrBoardRegulations && q.office.license == .current &&
    (licenseHearingFirst q).any (fun first => q.hearingHeldOn.any (fun hearing =>
       hearing.valid && first.stamp ≤ hearing.stamp))
def licenseHearingRows (src : String) (q : LicenseHearing) : Plan Effect :=
  let distributor := src == "30148"
  let subject := tradeOf distributor q.office
  let hearing := subject && q.violatesPartOrBoardRegulations && q.office.license == .current
  let first := licenseHearingFirst q
  let discipline := disciplineAfterHearing distributor q
  ⟨src,[[clause hearing False
           (.instruction "Give at least ten days' written time, place and show-cause notice, personally or by mail as for a deficiency determination."),
         clause (hearing && first.isSome) False (.deadline (first.getD q.notice.day)),
         clause discipline False (.instruction "Board may revoke the license."),
         clause (discipline && !distributor) False (.instruction "Board may suspend the wholesaler license."),
         clause (subject && needsComplianceAssurance distributor q.office.license)
           q.office.boardSatisfiedOfFutureCompliance
           (.instruction "Withhold a new license until satisfied that future compliance extends to this part and board rules and regulations.")]]⟩
def tobaccoOfficeExample (src : String) : TobaccoOffice :=
  let wholesale := ["30155","30156","30157","30158","30159"].contains src
  let issued := ["30140.1","30148","30158"].contains src
  let applying := ["30140","30141","30147","30155","30156","30157"].contains src
  ⟨!wholesale,wholesale,applying,src == "30151",!applying && src != "30140.1" && src != "30151",
    src != "30140.1" && src != "30151",true,applying,applying,!wholesale && applying,.cash,
    issued,if issued then .current else .missing,issued && !wholesale,true,src == "30151"⟩
def licenseHearingExample (src : String) : LicenseHearing :=
  let n := {assessmentExample .taxpayer with issuer := .board,day := ⟨2025,1,10⟩,route := .hand true false false}
  ⟨tobaccoOfficeExample src,true,true,true,n,some ⟨2025,1,20⟩⟩
theorem offices_and_different_bond_requirements :
    let d := tobaccoOfficeExample "30147"
    let w := tobaccoOfficeExample "30157"
    eligibleForTradeLicense true d ∧ !eligibleForTradeLicense true {d with requiredSecurityReceived := false} ∧
    eligibleForTradeLicense false w ∧ !w.requiredSecurityReceived ∧
    !tobaccoMustApply true {d with onlyAcceptsOrdersOrSellsFromOutsideToCaliforniaConsumers := true} ∧
    tradeLicenseOffense true {tobaccoOfficeExample "30149" with license := .current} := by decide +kernel
theorem hearing_notice_and_suspension :
    let q := licenseHearingExample "30148"
    disciplineAfterHearing true q ∧
    !disciplineAfterHearing true {q with hearingHeldOn := some ⟨2025,1,19⟩} ∧
    !needsComplianceAssurance true .suspended ∧ needsComplianceAssurance false .suspended := by decide +kernel
end TaxLaw.StateProcedureLaw
