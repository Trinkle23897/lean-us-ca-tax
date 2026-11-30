import TaxLaw.ConditionalCareBranches
namespace TaxLaw.RetailTransactionsLaw
open Lean
def branchesDieselRate (k : Bool) : LocalCases.Branches (DieselLot) (Option DieselIncrement) where
   subject := fun x => postSB1 k x
   overrideRule := fun x => excusedDiesel x
   elsewhere := fun _ => some (none)
   normal := fun x => some (some (publicShares x))
   exceptional := fun _ => some (some ⟨0,0,0⟩)

theorem decideDieselRate (k : Bool) (x : DieselLot) :
   some (increment k x) = (branchesDieselRate k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesDieselRate,increment] <;> grind

def branchesFarmFuel : LocalCases.Branches (DieselLot) (SalesAct.FuelBill) where
   subject := fun x => x.retailOrUseInCaliforniaOf60022Diesel &&
       (!x.facts.boughtWithoutSurTaxOnWrittenCertification || SalesAct.exemptDiesel x.facts) &&
       (!agriculturalRelief x || !x.facts.laterTaxable60050)
   overrideRule := fun x => agriculturalRelief x
   elsewhere := fun _ => none
   normal := fun x => (California.Sales.locationRate x.date x.place).map (fun r => SalesAct.fuelBill { invoicedFuel x with farmOrProcessingQualifiedWithEvidence:=false } (r-California.Sales.statewide))
   exceptional := fun x => (California.Sales.locationRate x.date x.place).map (fun r => SalesAct.fuelBill { invoicedFuel x with farmOrProcessingQualifiedWithEvidence:=true } (r-California.Sales.statewide))

theorem decideFarmFuel (x : DieselLot) :
   dieselAccount x = (branchesFarmFuel).assigned x := by
   apply Option.ext
   intro v
   rw [agricultural_rates]
   cases h : agriculturalRelief x <;> cases r : California.Sales.locationRate x.date x.place <;>
       simp [LocalCases.Branches.assigned,branchesFarmFuel,h,r,invoicedFuel] <;> grind

def branchesDieselCertificate : LocalCases.Branches (DieselLot) (CertifiedDiesel) where
   subject := fun x => since2011 x
   overrideRule := fun x => SalesAct.collectLater x.facts
   elsewhere := fun _ => some (⟨false,false,0⟩)
   normal := fun x => some (⟨SalesAct.exemptDiesel x.facts,false,0⟩)
   exceptional := fun x => some (⟨SalesAct.exemptDiesel x.facts,true,x.priceCents⟩)

theorem decideDieselCertificate (x : DieselLot) :
   some (certificateEffect x) = (branchesDieselCertificate).assigned x := by
   simp [LocalCases.Branches.assigned,branchesDieselCertificate,certificateEffect] <;> grind

def branchesLabelDuty : LocalCases.Branches (LabelAction) (Option LabelOffense) where
   subject := fun x => forbidden x
   overrideRule := fun _ => false
   elsewhere := fun _ => some (none)
   normal := fun _ => some (some ⟨5000,1,true⟩)
   exceptional := fun _ => none

theorem decideLabelDuty (x : LabelAction) :
   some (misdemeanor x) = (branchesLabelDuty).assigned x := by
   simp [LocalCases.Branches.assigned,branchesLabelDuty,misdemeanor] <;> grind

def branchesConstruction : LocalCases.Branches (Transport.Scope) (Bool) where
   subject := fun x => x.construingChapter
   overrideRule := fun x => x.contextOtherwiseRequires
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideConstruction (x : Transport.Scope) :
   some (governs x) = (branchesConstruction).assigned x := by
   simp [LocalCases.Branches.assigned,branchesConstruction,governs] <;> grind

def branchesMotor : LocalCases.Branches (VehicleStatus) (Bool) where
   subject := fun x => x.vehicleCode670 || x.offHighwaySubjectToIdentification
   overrideRule := fun _ => false
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => none

theorem decideMotor (x : VehicleStatus) :
   some (isVehicle x) = (branchesMotor).assigned x := by
   simp [LocalCases.Branches.assigned,branchesMotor,isVehicle] <;> grind

def branchesBoat : LocalCases.Branches (Transport.Watercraft) (Bool × Bool) where
   subject := fun x => x.designedForWaterNavigation
   overrideRule := fun x => Transport.excepted x
   elsewhere := fun _ => some ((false,false))
   normal := fun x => some ((true,x.componentSoldWithIt))
   exceptional := fun _ => some ((false,false))

theorem decideBoat (x : Transport.Watercraft) :
   some (Transport.waterResult x) = (branchesBoat).assigned x := by
   simp [LocalCases.Branches.assigned,branchesBoat,Transport.waterResult] <;> grind

def branchesPlane : LocalCases.Branches (Transport.Flight) (Bool) where
   subject := fun x => x.designedForPoweredAirNavigation
   overrideRule := fun x => x.rocketOrMissile
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decidePlane (x : Transport.Flight) :
   some (isAircraft x) = (branchesPlane).assigned x := by
   simp [LocalCases.Branches.assigned,branchesPlane,isAircraft] <;> grind

def branchesNoticingDealer : LocalCases.Branches (Transport.Transaction) (Option Transport.Retailer) where
   subject := fun x => x.retail && Transport.listed x.asset
   overrideRule := fun x => Transport.byDealer x
   elsewhere := fun _ => some (none)
   normal := fun _ => some (some .seller)
   exceptional := fun _ => some (some .dealerMustHoldPermitAndRemit)

theorem decideNoticingDealer (x : Transport.Transaction) :
   some (transferRetailer x) = (branchesNoticingDealer).assigned x := by
   simp [LocalCases.Branches.assigned,branchesNoticingDealer,transferRetailer,Transport.who] <;> grind

def branchesLeaseBuyout : LocalCases.Branches (Transport.LeaseEnd) (Bool × Bool) where
   subject := fun x => Transport.swift x
   overrideRule := fun x => x.contraryEvidence
   elsewhere := fun _ => some ((false,false))
   normal := fun _ => some ((true,false))
   exceptional := fun _ => some ((false,false))

theorem decideLeaseBuyout (x : Transport.LeaseEnd) :
   some (Transport.resale x) = (branchesLeaseBuyout).assigned x := by
   simp [LocalCases.Branches.assigned,branchesLeaseBuyout,Transport.resale] <;> grind

def branchesSaleOnly (k : Bool) : LocalCases.Branches (Transport.Transaction) (Bool) where
   subject := fun x => if k then Transport.registered x.asset else Transport.scope83 x
   overrideRule := fun x => if k then x.lease || Transport.license x else Transport.bar83 x
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideSaleOnly (k : Bool) (x : Transport.Transaction) :
   some (salesOnly k x) = (branchesSaleOnly k).assigned x := by
   cases k <;> simp [LocalCases.Branches.assigned,branchesSaleOnly,salesOnly,Transport.exempt82,Transport.exempt83] <;> grind

def branchesRetainPermit : LocalCases.Branches (Transport.Transaction) (Bool) where
   subject := fun x => Transport.exempt82 x || Transport.exempt83 x
   overrideRule := fun x => !x.sellerInBusinessOfThisKind
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideRetainPermit (x : Transport.Transaction) :
   some (retainsPermitDuties x) = (branchesRetainPermit).assigned x := by
   simp [LocalCases.Branches.assigned,branchesRetainPermit,retainsPermitDuties] <;> grind

def branchesRelated : LocalCases.Branches (Transport.Related) (Bool) where
   subject := fun x => Transport.listed x.sale.asset
   overrideRule := fun x => x.trust.any Transport.toTrust
   elsewhere := fun _ => some (false)
   normal := fun x => some (Transport.family x)
   exceptional := fun _ => some (true)

theorem decideRelated (x : Transport.Related) :
   some (Transport.exempt85 x) = (branchesRelated).assigned x := by
   simp [LocalCases.Branches.assigned,branchesRelated,Transport.exempt85] <;> grind

def branchesDueNow : LocalCases.Branches (TaxableUse) (Option (Nat × Registration.Penalties)) where
   subject := fun x => x.firstCoveredUseInCalifornia.any California.Date.valid && Transport.listed x.property
   overrideRule := fun x => Transport.registered x.property || Transport.identified x.property || Transport.trailer x.property
   elsewhere := fun _ => some (none)
   normal := fun x => some (x.firstCoveredUseInCalifornia.map fun d => (d.stamp,.asIf6451))
   exceptional := fun x => some (x.firstCoveredUseInCalifornia.map fun d => (d.stamp,if Transport.registered x.property then .section6292 else .section6293))

theorem decideDueNow (x : TaxableUse) :
   some (payableNow x) = (branchesDueNow).assigned x := by
   cases d : x.firstCoveredUseInCalifornia <;> simp [LocalCases.Branches.assigned,branchesDueNow,payableNow,Registration.regime,d] <;> grind

def branchesRoute (k : Registration.Chapter) : LocalCases.Branches (Filing) (Option Registration.Purchaser) where
   subject := fun x => Registration.trigger x.trans k
   overrideRule := fun x => x.form.submittedStamp.isSome
   elsewhere := fun _ => some (none)
   normal := fun x => some (some ⟨Registration.office x.trans.asset,false,false,Registration.defaults x.form⟩)
   exceptional := fun x => some (some ⟨Registration.office x.trans.asset,false,true,Registration.defaults x.form⟩)

theorem decideRoute (k : Registration.Chapter) (x : Filing) :
   some (registrationRoute k x) = (branchesRoute k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesRoute,registrationRoute,Registration.payable] <;> grind

def branchesDealerPay : LocalCases.Branches (Registration.Submission) (Registration.Route) where
   subject := fun x => Registration.covered x
   overrideRule := fun x => Registration.irregular x || Registration.exempted x
   elsewhere := fun _ => some (.ordinaryRemittance)
   normal := fun x => some (.dmv (Registration.obligation x))
   exceptional := fun x => some (if Registration.irregular x then .review else .ordinaryRemittance)

theorem decideDealerPay (x : Registration.Submission) :
   some (Registration.route x) = (branchesDealerPay).assigned x := by
   simp [LocalCases.Branches.assigned,branchesDealerPay,Registration.route] <;> grind

def branchesClearance : LocalCases.Branches (Clearance) (Option Registration.Destination × Bool) where
   subject := fun x => (clearanceOffice x.property).isSome
   overrideRule := fun x => !certificateValid x
   elsewhere := fun _ => some ((none,false))
   normal := fun x => some ((clearanceOffice x.property,x.issuedAlteredForgedOrUsedContraryToRequirements))
   exceptional := fun x => some ((none,x.issuedAlteredForgedOrUsedContraryToRequirements))

theorem decideClearance (x : Clearance) :
   some (clearTitle x) = (branchesClearance).assigned x := by
   cases h : clearanceOffice x.property <;> simp [LocalCases.Branches.assigned,branchesClearance,clearTitle,h] <;> grind
end TaxLaw.RetailTransactionsLaw
