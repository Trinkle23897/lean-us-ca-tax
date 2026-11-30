import TaxLaw.FuelPermit
import TaxLaw.FranchiseRightsAdministration
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

structure FuelEnterprise where
  importerForSelfOrPrincipalOfImporter : Bool := false
  ownerEnteringWithoutImporterOfRecord : Bool := false
  inventoryPositionOnRecords : Bool := false
  storageAndTerminalServicesContract : Bool := false
  ownsOperatesOrControlsRefinery : Bool := false
  ownsOperatesOrControlsTerminal : Bool := false
  ownsFuelInThatTerminal : Bool := false
  ownsBulkFuelOutsideTerminal : Bool := false
  blendsOrConvertsOutsideBulkSystem : Bool := false
  deriving Repr, ToJson, FromJson
def enterpriseRoles (e : FuelEnterprise) : FuelSale.Roles :=
  let position := e.inventoryPositionOnRecords || e.storageAndTerminalServicesContract ||
    (e.ownsOperatesOrControlsTerminal && e.ownsFuelInThatTerminal)
  ⟨e.importerForSelfOrPrincipalOfImporter || e.ownerEnteringWithoutImporterOfRecord,
    position,e.ownsOperatesOrControlsRefinery,e.ownsOperatesOrControlsTerminal,
    position || e.ownsBulkFuelOutsideTerminal,e.blendsOrConvertsOutsideBulkSystem⟩
def roleRows (r : FuelSale.Roles) : List (List (Norm Effect)) :=
  [directRow r.blender "Blender.",directRow r.enters "Enterer.",directRow r.positionHolder "Position holder.",
   directRow r.refiner "Refiner.",directRow r.terminalOperator "Terminal operator.",
   directRow r.throughputter "Throughputter."]
def enterpriseRows (src : String) (q : FuelEnterprise) : Plan Effect :=
  let r := enterpriseRoles q
  ⟨src,directRow (FuelSale.supplies r) "Included as a supplier of the fuel covered by this part." :: roleRows r⟩
def terminalEnterprise : FuelEnterprise :=
  { ownsOperatesOrControlsTerminal := true, ownsFuelInThatTerminal := true }
theorem terminal_stock_holder :
    let r := enterpriseRoles terminalEnterprise
    r.positionHolder ∧ r.throughputter ∧ r.terminalOperator ∧ FuelSale.supplies r ∧
    FuelSale.supplies (enterpriseRoles {blendsOrConvertsOutsideBulkSystem := true}) := by decide +kernel

inductive FuelAuthority where
  | supplier | interstate | ultimate | exemptBus | qualifiedHighway | government | other
  deriving DecidableEq, Repr, ToJson, FromJson
def fuelLicenseCategory : FuelAuthority → FuelSale.Licensee
  | .supplier => .supplier | .interstate => .interstate | .ultimate => .ultimate
  | .exemptBus => .exemptBus | .qualifiedHighway => .highway | .government => .government | .other => .other
structure FuelEngagement where
  currentEnterprise : FuelEnterprise
  currentlyRemovesEntersSellsBlendsHoldsOrOperates : Bool
  currentLicenses : List FuelAuthority
  usingAsInterstateUser : Bool := false
  sellsUndyedToUltimateUser : Bool := false
  purchaserUsesForFarmingOrExemptBus : Bool := false
  usingAsExemptBus : Bool := false
  deliversBackupTaxFuelAsQualifiedOperator : Bool := false
  governmentOperatingDieselOnCaliforniaHighways : Bool := false
  seekingQualifiedHighwayOperation : Bool := false
  irsDyedPermission : Bool := false
  supplierLicenseCoversUltimateSales : Bool := false
  deriving Repr, ToJson, FromJson
def continuingActivity (q : FuelEngagement) : FuelAuthority → Bool
  | .supplier => FuelSale.supplies (enterpriseRoles q.currentEnterprise) &&
    q.currentlyRemovesEntersSellsBlendsHoldsOrOperates
  | .interstate => q.usingAsInterstateUser
  | .ultimate => q.sellsUndyedToUltimateUser && q.purchaserUsesForFarmingOrExemptBus
  | .exemptBus => q.usingAsExemptBus
  | .qualifiedHighway => q.deliversBackupTaxFuelAsQualifiedOperator
  | .government => q.governmentOperatingDieselOnCaliforniaHighways
  | .other => false
def mayRevokeFuel (diesel : Bool) (q : FuelEngagement) (k : FuelAuthority) :=
  q.currentLicenses.contains k && FuelSale.inactiveRevoke diesel (fuelLicenseCategory k) (continuingActivity q k)
def enterpriseRevocations (src : String) (q : FuelEngagement) : Plan Effect :=
  let diesel := src == "60181"
  let revoke := fun (k : FuelAuthority) (role : String) => directRow (mayRevokeFuel diesel q k)
    ("Board may revoke the inactive " ++ role ++ " license.")
  let core := revoke .supplier "supplier" :: roleRows (enterpriseRoles q.currentEnterprise)
  ⟨src,if diesel then [directRow true "Apply discretionary revocation individually to each license."] ++
    core ++ [revoke .interstate "interstate user",revoke .ultimate "ultimate vendor",revoke .exemptBus "exempt bus",
      revoke .qualifiedHighway "qualified highway vehicle operator",revoke .government "government entity"]
    else core⟩
def highwaySeparateLicense (q : FuelEngagement) :=
  q.seekingQualifiedHighwayOperation &&
    ![FuelAuthority.exemptBus,.government,.interstate].any q.currentLicenses.contains
def vendorMayCombine (q : FuelEngagement) :=
  continuingActivity q .ultimate && FuelSale.supplies (enterpriseRoles q.currentEnterprise) &&
    q.currentLicenses.contains .supplier
def unlicensedUltimate (q : FuelEngagement) :=
  continuingActivity q .ultimate && !q.currentLicenses.contains .ultimate &&
    !(vendorMayCombine q && q.supplierLicenseCoversUltimateSales)
def operatorPermitRows (src : String) (q : FuelEngagement) : Plan Effect :=
  ⟨src,if src == "60151" then [
    directRow (continuingActivity q .ultimate) "Secure a license before acting as an ultimate vendor." ++
      directRow (unlicensedUltimate q) "Unlicensed ultimate vendor activity is unlawful.",
    directRow (vendorMayCombine q) "The supplier license may also cover ultimate vendor activity."]
    else [
      directRow (highwaySeparateLicense q) "Apply for a qualified highway vehicle operator license before beginning." ++
      directRow (q.seekingQualifiedHighwayOperation && !q.irsDyedPermission)
        "Issue a license only with IRS dyed-highway qualification under 26 CFR 48.4082-4.",
      directRow (q.seekingQualifiedHighwayOperation && !highwaySeparateLicense q)
        "The existing exempt bus, government or interstate license satisfies the separate-license requirement."]⟩
def vendorLicenseExample : FuelEngagement :=
  { currentEnterprise := terminalEnterprise, currentlyRemovesEntersSellsBlendsHoldsOrOperates := true,
    currentLicenses := [.supplier,.interstate], sellsUndyedToUltimateUser := true,
    purchaserUsesForFarmingOrExemptBus := true, supplierLicenseCoversUltimateSales := true,
    seekingQualifiedHighwayOperation := true, irsDyedPermission := true }
def expiredActivityExample (diesel : Bool) : FuelEngagement :=
  { currentEnterprise := {}, currentlyRemovesEntersSellsBlendsHoldsOrOperates := false,
    currentLicenses := if diesel then [.supplier,.interstate] else [.supplier] }
theorem distinct_license_exceptions :
    let q := vendorLicenseExample
    !mayRevokeFuel true q .supplier ∧ mayRevokeFuel true q .interstate ∧
    !mayRevokeFuel false q .interstate ∧ !unlicensedUltimate q ∧ !highwaySeparateLicense q ∧
    unlicensedUltimate {q with supplierLicenseCoversUltimateSales := false} ∧
    highwaySeparateLicense {q with currentLicenses := [.supplier]} := by decide +kernel

structure PermitHearing where
  licenseUnderPartRevokedForCauseBeforeFiling : Bool
  boardFoundBadFaith : Bool
  boardFoundNotRealParty : Bool
  hearingGranted : Bool
  timeAndPlaceGivenInWriting : Bool
  noticeDays : Nat
  deriving Repr, ToJson, FromJson
def refusalEvidence (q : PermitHearing) : FuelSale.Refusal :=
  ⟨q.licenseUnderPartRevokedForCauseBeforeFiling,q.boardFoundBadFaith,q.boardFoundNotRealParty,
    q.hearingGranted,q.timeAndPlaceGivenInWriting,q.noticeDays⟩
def refuseFuelLicenseRows (src : String) (q : PermitHearing) : Plan Effect :=
  let r := refusalEvidence q
  ⟨src,[
    directRow (FuelSale.mayRefuse r) "Board may refuse the license." ++
      directRow (FuelSale.refusalGround r && !FuelSale.mayRefuse r)
        "Before refusal grant a hearing with at least ten days' written notice of time and place.",
    directRow r.formerlyRevokedForCause "A former license under this part was revoked by the board for cause before filing.",
    directRow (r.foundBadFaith || r.foundNotRealParty) "Board finds bad faith or that the real interested party did not apply."]⟩
def refusalCase : PermitHearing := ⟨true,false,false,true,true,10⟩
theorem license_notice_boundary :
    FuelSale.mayRefuse (refusalEvidence refusalCase) ∧
    !FuelSale.mayRefuse (refusalEvidence {refusalCase with noticeDays := 9}) := by decide +kernel
end TaxLaw.StateProcedureLaw
