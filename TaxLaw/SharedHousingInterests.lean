import TaxLaw.ExtendingSeparateLevy

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive ProjectType where
  | apartment | cooperative | feeTimeshare | otherTimeshareProject | parkTransfer62_1 | excluded
  deriving Repr, DecidableEq, ToJson, FromJson
structure HousingProject where
  kind : ProjectType
  request : Date
  boardRequests : Bool
  approvalCertified : Bool
  notifiedMembersCertified : Bool
  subdivisionOfExisting : Bool
  recordedMapOrWaiverFindingFiled : Bool
  recordedFloorAndPlot : Bool
  filedFloor : Bool
  plotRequested : Bool
  filedPlot : Bool
  schedulingAndDatedOwnerList : Bool
  assessorFoundConditions : Bool
  parkMemberAddressesAndOtherData : Bool
  parkInterests : Nat
  interestsTransferred : Nat
  stop : Option Date
  approvedStopAndAddress : Bool
  lienYear : Nat
  values : List Nat
  itemizedTaxes : List Nat
  firstAssessment : Bool
  requestedFee : Nat
  allowableCosts : Nat
  ownerWeight : Nat
  totalWeight : Nat
  ownerTax : Nat
  unpaidInstallment : Bool
  unpaidAtDefault : Bool
  unpaidOnPriorRoll : Bool
  penaltiesAndCosts : Nat
  deriving Repr, ToJson, FromJson
def housingProjectRows (src : String) (p : HousingProject) : Plan RegionalEffect :=
  let coop := p.kind==.cooperative
  let apartment := p.kind==.apartment
  let feeEstate := p.kind==.feeTimeshare
  let regular := p.kind==.otherTimeshareProject
  let park := p.kind==.parkTransfer62_1
  let housing := src=="2188.7"
  let estate := src=="2188.8"
  let timeshare := estate || src=="2188.9"
  let board := p.approvalCertified && (if housing then p.notifiedMembersCertified else !park || p.boardRequests)
  let mapOK := !p.subdivisionOfExisting || p.recordedMapOrWaiverFindingFiled
  let plot := p.filedFloor && p.filedPlot && p.recordedFloorAndPlot
  let timeData := p.filedFloor && (!p.plotRequested || p.filedPlot) && p.schedulingAndDatedOwnerList
  let parkData := p.parkInterests>0 && p.interestsTransferred>0 && p.interestsTransferred≤p.parkInterests && p.parkMemberAddressesAndOtherData
  let qualifies := if housing then (coop || apartment) && plot && mapOK
    else if timeshare then (if estate then feeEstate else regular) && timeData && p.assessorFoundConditions
    else park && parkData && p.assessorFoundConditions
  let filed := p.request.valid && board && qualifies
  let endDay := p.stop.getD p.request
  let canStop := timeshare && filed && p.stop.isSome && paidByDate endDay (some p.request) && p.approvedStopAndAddress
  let ends := canStop && LevyAuthority.reached endDay p.lienYear
  let year := LevyAuthority.firstSeparate p.request
  let active := filed && year≤p.lienYear && !ends
  let row := regionalRow active
  let all := regionalRow true
  let amounts := fun (ns : List Nat) => ns.flatMap (regionalAmount active)
  let start := startsOn filed ⟨year,1,1⟩ ++ row "Separate each lien date. Binds successors."
  let terminate := startsOn canStop ⟨LevyAuthority.firstSeparate endDay,1,1⟩ ++
    regionalRow ends "Consolidate into unitemized project assessment. Ordinary lien treatment. End separate fees."
  let annual := dueOn (active && p.lienYear>year) ⟨p.lienYear,4,1⟩ ++
    row "Annual statement of known changes. Information closed to public except §408."
  let total := row "Enter secured total to entity. Notify increased assessments under §619." ++ regionalAmount active p.values.sum
  let bill := row "Single bill to entity with itemized taxes." ++ amounts p.itemizedTaxes
  let late := active && p.unpaidAtDefault
  let tax := p.ownerTax+p.penaltiesAndCosts
  let info := all "Assessor gives principal office notice of provisions and implementation."
  let fee := min p.requestedFee p.allowableCosts
  let ownerFee := (fee : Rat)*p.ownerWeight/p.totalWeight
  let prorate := active && p.totalWeight>0 && p.ownerWeight≤p.totalWeight
  let countyFee := row "County may charge costs subject to Government Code §54985 on initial and subsequent bills. To general fund." ++
    regionalAmount active fee
  let timeStart := [start,row "Recurrent exclusive use or occupancy value." ++ amounts p.values,parcelTest qualifies,parcelTest board,
    parcelTest timeData ++ annual,all "Subdivision Map Act inapplicable. No other agency approval."]
  let rows := match src with
  | "2188.7" => [start,regionalRow (active && apartment) "Exclusive occupancy and undivided land." ++
    regionalRow (active && coop) "Exclusive occupancy transferable with stock only, plus common area." ++ amounts p.values,
    parcelTest qualifies,parcelTest board,parcelTest plot,regionalRow (!mapOK) "Withhold valuation, assessment and parcel numbers pending map or waiver finding.",
    regionalRow (active && coop) "Secured roll. Two installments permitted notwithstanding local election.",
    regionalRow (active && coop && p.unpaidInstallment) "May collect as unsecured.",
    regionalRow (late && coop) "Transfer to unsecured roll." ++ regionalAmount (late && coop) tax,
    regionalRow (active && apartment) "Secured lien on individual interest only.",info,
    regionalRow (active && p.firstAssessment) "May charge initial cost on bill." ++ regionalAmount (active && p.firstAssessment) fee]
  | "2188.8" => timeStart ++ [row "Secured lien on individual estate only.",regionalRow late "May transfer to unsecured roll." ++ regionalAmount late tax,
    regionalRow (feeEstate && p.unpaidOnPriorRoll) "May transfer prior default to unsecured.",info,countyFee ++ measured prorate ownerFee,
    regionalRow feeEstate "Fee simple. Exclude leaseholds and terms of years.",terminate]
  | "2188.9" => timeStart ++ [total,row "Secured lien on entire project.",bill,info,countyFee,parcelTest regular,terminate]
  | _ => [start,row "Transferred pro rata interest value." ++ amounts p.values,parcelTest qualifies,parcelTest board,parcelTest parkData,
    all "Report outstanding interests.",all "Report transfers causing ownership change and owners' names and addresses.",
    all "Supply other requested information.",annual,all "No map or other agency approval.",total,row "Secured lien on park.",
    bill ++ row "Itemize fees too.",all "Assessor informs park owners and governing board.",countyFee ++ measured prorate ownerFee,
    row "Collect allocated fee and itemized tax from transferee. Deduct from remaining members' proportional charge." ++
      measured prorate (ownerFee+p.ownerTax)]
  ⟨src,rows⟩
def commonAssessment (k : ProjectType) : HousingProject :=
  ⟨k,⟨2024,11,1⟩,true,true,true,true,true,true,true,true,true,true,true,true,12,2,
    none,false,2026,[6000000,4500000],[65000,47000],false,3200,3000,1,2,47000,true,true,false,5700⟩
theorem separate_after_sixty_not_on_sixty :
    LevyAuthority.firstSeparate ⟨2024,11,1⟩ = 2025 ∧ LevyAuthority.firstSeparate ⟨2024,11,2⟩ = 2026 := by decide +kernel
end TaxLaw.StateProcedureLaw
