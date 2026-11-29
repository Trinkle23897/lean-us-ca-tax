import TaxLaw.ReferencePresentation
namespace TaxLaw.ConstructionLaw
open Lean
inductive Referral where
 | s5
 | s12
 | s37
 | s140
 | s153
 | s226
 | s878
 | s885
 | s1023
 | s1063
 | s1505
 | s2046
 | s4084
 | s4227
 | s4405
 | s4414
 | s4484
 | s5003
 | s5045
 | s5068
 | s5182
 | s5216
 | s5244
 | s5403
 | s5512
 | s5558
 | s5663
 | s6040
 | s6117
 | s6207
 | s6216
 | s6327
 | s6344
 | s6422
 | s6504
 | s6515
 | s6533
 | s6612
 | s6864
 | s6904
 | s7012
 | s7103
 | s7124
 | s7328
 | s7410
 | s7437
 | s7465
 | s7487
 | s7613
 | s7655
 | s9834
 deriving Repr,DecidableEq,ToJson,FromJson
def Referral.parts : Referral → List PointerPart
 | .s5 =>
   [.see "For rates of tax on nonresident aliens," "section 871.",
    .see "For doubling of tax on citizens of certain foreign countries," "section 891.",
    .see "For rate of withholding in the case of nonresident aliens," "section 1441.",
    .see "For alternative minimum tax," "section 55.",
    .see "For limitation on tax in case of income of members of Armed Forces, astronauts, and victims of certain terrorist attacks on death," "section 692.",
    .see "For computation of tax where taxpayer restores substantial amount held under claim of right," "section 1341."]
 | .s12 =>
   [.see "For tax on the unrelated business income of certain charitable and other corporations exempt from tax under this chapter," "section 511.",
    .see "For accumulated earnings tax and personal holding company tax," "parts I and II of subchapter G (sec. 531 and following).",
    .see "For doubling of tax on corporations of certain foreign countries," "section 891.",
    .see "For rate of withholding in case of foreign corporations," "section 1442.",
    .see "For alternative minimum tax," "section 55."]
 | .s37 =>
   [.see "For credit against the tax imposed by this subtitle for overpayments of tax," "section 6401."]
 | .s140 =>
   [.introduction "For exemption of",
    .see "Allowances and expenditures to meet losses sustained by persons serving the United States abroad, due to appreciation of foreign currencies," "section 5943 of title 5 , United States Code.",
    .see "Benefits under laws administered by the Department of Veterans Affairs," "section 5301 of title 38 , United States Code.",
    .see "Earnings of ship contractors deposited in special reserve funds," "section 53507 of title 46 , United States Code.",
    .see "Income derived from Federal Reserve banks, including capital stock and surplus," "section 7 of the Federal Reserve Act ( 12 U.S.C. 531 ).",
    .see "Special pensions of persons on Army and Navy medal of honor roll," "38 U.S.C. 1562(a) –(c).",
    .see "For extension of military income tax-exemption benefits to commissioned officers of Public Health Service in certain circumstances," "section 212 of the Public Health Service Act ( 42 U.S.C. 213 )."]
 | .s153 =>
   [.see "For deductions of estates and trusts, in lieu of the exemptions under section 151," "section 642(b).",
    .see "For exemptions of nonresident aliens," "section 873(b)(3).",
    .see "For determination of marital status," "section 7703."]
 | .s226 =>
   [.see "For deductions in respect of a decedent," "section 691."]
 | .s878 =>
   [.see "For special provisions relating to foreign educational, charitable, and other exempt organizations," "sections 512(a) and 4948."]
 | .s885 =>
   [.see "For special provisions relating to foreign corporations carrying on an insurance business within the United States," "section 842.",
    .see "For rules applicable in determining whether any foreign corporation is engaged in trade or business within the United States," "section 864(b).",
    .see "For adjustment of tax in case of corporations of certain foreign countries," "section 896.",
    .see "For allowance of credit against the tax in case of a foreign corporation having income effectively connected with the conduct of a trade or business within the United States," "section 906.",
    .see "For withholding at source of tax on income of foreign corporations," "section 1442."]
 | .s1023 =>
   [.see "For certain distributions by a corporation which are applied in reduction of basis of stock," "section 301(c)(2).",
    .see "For basis in case of construction of new vessels," "chapter 533 of title 46, United States Code."]
 | .s1063 =>
   [.see "For nonrecognition of gain in connection with the transfer of obsolete vessels to the Maritime Administration under chapter 573 of title 46, United States Code," "section 57307 of title 46 .",
    .see "For recognition of gain or loss in connection with the construction of new vessels," "chapter 533 of title 46, United States Code."]
 | .s1505 =>
   [.see "For suspension of running of statute of limitations when notice in respect of a deficiency is mailed to one corporation," "section 6503(a)(1).",
    .see "For allocation of income and deductions of related trades or businesses," "section 482."]
 | .s2046 =>
   [.see "For provisions relating to the effect of a qualified disclaimer for purposes of this chapter," "section 2518."]
 | .s4084 =>
   [.see "For provisions to relieve farmers from excise tax in the case of gasoline used on the farm for farming purposes," "section 6420.",
    .see "For provisions to relieve purchasers of gasoline from excise tax in the case of gasoline used for certain nonhighway purposes, used by local transit systems, or sold for certain exempt purposes," "section 6421.",
    .see "For provisions to relieve purchasers from excise tax in the case of taxable fuel not used for taxable purposes," "section 6427."]
 | .s4227 =>
   [.see "For exception for a sale to an Indian tribal government (or its subdivision) for the exclusive use of an Indian tribal government (or its subdivision)," "section 7871."]
 | .s4405 =>
   [.see "For penalties and other administrative provisions applicable to this subchapter," "sections 4421 to 4423, inclusive; and subtitle F."]
 | .s4414 =>
   [.see "For penalties and other general and administrative provisions applicable to this subchapter," "sections 4421 to 4423, inclusive; and subtitle F."]
 | .s4484 =>
   [.see "For penalties and administrative provisions applicable to this subchapter," "subtitle F.",
    .see "For exemption for uses by Indian tribal governments (or their subdivisions)," "section 7871."]
 | .s5003 =>
   [.see "For provisions authorizing the withdrawal of distilled spirits free of tax for use by Federal or State agencies," "sections 5214(a)(2) and 5313.",
    .see "For provisions authorizing the withdrawal of distilled spirits free of tax by nonprofit educational organizations, scientific universities or colleges of learning, laboratories, hospitals, blood banks, sanitariums, and charitable clinics," "section 5214(a)(3).",
    .see "For provisions authorizing the withdrawal of certain imported distilled spirits from customs custody without payment of tax," "section 5232.",
    .see "For provisions authorizing the withdrawal of denatured distilled spirits free of tax," "section 5214(a)(1).",
    .see "For provisions exempting from tax distilled spirits for use in production of vinegar by the vaporizing process," "section 5505(j).",
    .see "For provisions relating to the withdrawal of wine spirits without payment of tax for use in the production of wine," "section 5373.",
    .see "For provisions exempting from tax volatile fruit-flavor concentrates," "section 5511.",
    .see "For provisions authorizing the withdrawal of distilled spirits from bonded premises without payment of tax for export," "section 5214(a)(4).",
    .see "For provisions authorizing withdrawal of distilled spirits without payment of tax to customs bonded warehouses for export," "section 5214(a)(9).",
    .see "For provisions relating to withdrawal of distilled spirits without payment of tax as supplies for certain vessels and aircraft," "19 U.S.C. 1309 .",
    .see "For provisions authorizing regulations for withdrawal of distilled spirits for use of United States free of tax," "section 7510.",
    .see "For provisions relating to withdrawal of distilled spirits without payment of tax to foreign-trade zones," "19 U.S.C. 81c .",
    .see "For provisions relating to exemption from tax of taxable articles going into the possessions of the United States," "section 7653(b).",
    .see "For provisions authorizing the withdrawal of distilled spirits without payment of tax for use in certain research, development, or testing," "section 5214(a)(10).",
    .see "For provisions authorizing the withdrawal of distilled spirits without payment of tax for transfer to manufacturing bonded warehouses for manufacturing for export," "section 5214(a)(6).",
    .see "For provisions authorizing the withdrawal of articles from the bonded premises of a distilled spirits plant free of tax when contained in an article," "section 5214(a)(11).",
    .see "For provisions relating to allowance for certain losses in bond," "section 5008(a)."]
 | .s5045 =>
   [.both "For provisions relating to the establishment and operation of wineries," "subchapter F" "for penalties pertaining to wine," "subchapter J."]
 | .s5068 =>
   [.see "For general administrative provisions applicable to the assessment, collection, refund, etc., of taxes," "subtitle F."]
 | .s5182 =>
   [.both "For provisions requiring recordkeeping by wholesale liquor dealers," "section 5121" "by retail liquor dealers," "section 5122."]
 | .s5216 =>
   [.see "For general provisions relating to operations on bonded premises" "part I of this subchapter."]
 | .s5244 =>
   [.see "For provisions authorizing the withdrawal from the bonded premises of a distilled spirits plant of denatured distilled spirits," "section 5214(a)(1).",
    .see "For provisions requiring a permit to procure specially denatured distilled spirits," "section 5271."]
 | .s5403 =>
   [.see "For authority of Secretary to disapprove brewers’ bonds," "section 5551.",
    .see "For authority of Secretary to require the installation and use of meters, tanks, and other apparatus," "section 5552.",
    .see "For deposit of United States bonds or notes in lieu of sureties," "section 9303 of title 31 , United States Code."]
 | .s5512 =>
   [.see "For applicability of all provisions of this chapter pertaining to distilled spirits and wines, including those requiring payment of tax, to volatile fruit-flavor concentrates sold, transported, or used in violation of law or regulations," "section 5001(a)(6)."]
 | .s5558 =>
   [.see "For provisions relating to the authority of internal revenue enforcement officers," "section 7608."]
 | .s5663 =>
   [.see "For penalties of common application pertaining to liquors, including wines," "part IV."]
 | .s6040 =>
   [.see "For the notice required of persons acting in a fiduciary capacity for taxpayers or for transferees," "sections 6212, 6901(g), and 6903.",
    .see "For application by fiduciary for determination of tax and discharge from personal liability therefor," "section 2204.",
    .see "For the notice required of taxpayers for redetermination of taxes claimed as credits," "sections 905(c) and 2016.",
    .see "For exemption certificates required to be furnished to employers by employees," "section 3402(f)(2), (3), (4), and (5).",
    .see "For receipts, constituting information returns, required to be furnished to employees," "section 6051.",
    .repeal6040,
    .see "For information required with respect to the redemption of stamps," "section 6805.",
    .see "For the statement required to be filed by a corporation expecting a net operating loss carryback or unused excess profits credit carryback," "section 6164.",
    .see "For the application, which a taxpayer may file for a tentative carryback adjustment of income taxes," "section 6411."]
 | .s6117 =>
   [.see "For inspection of records, returns, etc., concerning gasoline or lubricating oils," "section 4102."]
 | .s6207 =>
   [.see "For prohibition of suits to restrain assessment of any tax," "section 7421.",
    .see "For prohibition of assessment of taxes against insolvent banks," "section 7507.",
    .see "For assessment where property subject to tax has been sold in a distraint proceeding without the tax having been assessed prior to such sale," "section 6342.",
    .see "For assessment with respect to taxes required to be paid by chapter 52," "section 5703.",
    .see "For assessment in case of distilled spirits removed from place where distilled and not deposited in bonded warehouse," "section 5006(c).",
    .see "For period of limitation upon assessment," "chapter 66."]
 | .s6216 =>
   [.see "For procedures relating to receivership proceedings," "subchapter B of chapter 70.",
    .see "For procedures relating to jeopardy assessments," "subchapter A of chapter 70.",
    .see "For procedures relating to claims against transferees and fiduciaries," "chapter 71.",
    .see "For procedures relating to partnership items," "subchapter C."]
 | .s6327 =>
   [.see "For lien in case of tax on distilled spirits," "section 5004.",
    .see "For exclusion of tax liability from discharge in cases under title 11 of the United States Code," "section 523 of such title 11.",
    .see "For recognition of tax liens in cases under title 11 of the United States Code," "sections 545 and 724 of such title 11.",
    .see "For collection of taxes in connection with plans for individuals with regular income in cases under title 11 of the United States Code," "section 1328 of such title 11.",
    .see "For provisions permitting the United States to be made party defendant in a proceeding in a State court for the foreclosure of a lien upon real estate where the United States may have a claim upon the premises involved," "section 2410 of Title 28 of the United States Code.",
    .see "For priority of lien of the United States in case of insolvency," "section 3713(a) of title 31 , United States Code."]
 | .s6344 =>
   [.introduction "For period within which levy may be begun in case of",
    .see "Income, estate, and gift taxes, and taxes imposed by chapter 41, 42, 43, or 44," "sections 6502(a) and 6503(a)(1).",
    .see "Employment and miscellaneous excise taxes," "section 6502(a).",
    .see "For distraint proceedings against delinquent internal revenue officers," "section 7804(c).",
    .introduction "For provisions relating to",
    .see "Stamps, marks and brands," "section 6807.",
    .see "Administration of real estate acquired by the United States," "section 7506."]
 | .s6422 =>
   [.see "For limitations on credits and refunds," "subchapter B of chapter 66.",
    .see "For overpayment in case of adjustments to accrued foreign taxes," "section 905(c).",
    .see "For credit or refund in case of deficiency dividends paid by a personal holding company," "section 547.",
    .see "For refund, credit, or abatement of amounts disallowed by courts upon review of Tax Court decision," "section 7486.",
    .see "For refund or redemption of stamps," "chapter 69.",
    .see "For abatement, credit, or refund in case of jeopardy assessments," "chapter 70.",
    .see "For restrictions on transfers and assignments of claims against the United States," "section 3727 of title 31 , United States Code.",
    .see "For set-off of claims against amounts due the United States," "section 3728 of title 31 , United States Code.",
    .see "For special provisions relating to alcohol and tobacco taxes," "subtitle E.",
    .see "For credit or refund in case of deficiency dividends paid by a regulated investment company or real estate investment trust," "section 860."]
 | .s6504 =>
   [.introduction "For limitation period in case of",
    .see "Adjustments to accrued foreign taxes," "section 905(c).",
    .see "Change of treatment with respect to itemized deductions where taxpayer and his spouse make separate returns," "section 63(e)(3).",
    .see "Involuntary conversion of property," "section 1033(a)(2)(C) and (D).",
    .see "Application by fiduciary for discharge from personal liability for estate tax," "section 2204.",
    .see "Insolvent banks and trust companies," "section 7507.",
    .see "Service in a combat zone, etc.," "section 7508.",
    .see "Claims against transferees and fiduciaries," "chapter 71.",
    .see "Assessments to recover excessive amounts paid under section 6420 (relating to gasoline used on farms), 6421 (relating to gasoline used for certain nonhighway purposes or by local transit systems), or 6427 (relating to fuels not used for taxable purposes) and assessments of civil penalties under section 6675 for excessive claims under section 6420, 6421, or 6427," "section 6206.",
    .see "Assessment and collection of interest," "section 6601(g).",
    .see "Assessment of civil penalties under section 6694 or 6695," "section 6696(d)(1)."]
 | .s6515 =>
   [.introduction "For limitations in case of",
    .see "Deficiency dividends of a personal holding company," "section 547.",
    .see "Tentative carry-back adjustments," "section 6411.",
    .see "Service in a combat zone, etc.," "section 7508.",
    .see "Suits for refund by taxpayers," "section 6532(a).",
    .see "Deficiency dividends of a regulated investment company or real estate investment trust," "section 860."]
 | .s6533 =>
   [.see "For period of limitation in respect of civil actions for fines, penalties, and forfeitures," "section 2462 of Title 28 of the United States Code.",
    .see "For extensions of time by reason of armed service in a combat zone," "section 7508.",
    .see "For suspension of running of statute until 3 years after termination of hostilities," "section 3287 of Title 18 ."]
 | .s6612 =>
   [.see "For interest on judgments for overpayments," "28 U.S.C. 2411(a) .",
    .see "For provisions prohibiting interest on certain adjustments in tax," "section 6413(a).",
    .see "For other restrictions on interest," "sections 2014(e) (relating to refunds attributable to foreign tax credits), 6412 (relating to floor stock refunds), 6413(d) (relating to taxes under the Federal Unemployment Tax Act), 6416 (relating to certain taxes on sales and services), 6419 (relating to the excise tax on wagering), 6420 (relating to payments in the case of gasoline used on the farm for farming purposes), and 6421 (relating to payments in the case of gasoline used for certain nonhighway purposes or by local transit systems)."]
 | .s6864 =>
   [.see "For termination of extensions of time for payment of income tax granted to corporations expecting carrybacks in case of jeopardy," "section 6164(h)."]
 | .s6904 =>
   [.see "For prohibition of suits to restrain enforcement of liability of transferee, or fiduciary," "section 7421(b)."]
 | .s7012 =>
   [.see "For provisions relating to registration in connection with firearms," "sections 5802, 5841, and 5861.",
    .see "For special rules with respect to registration by persons engaged in receiving wagers," "section 4412.",
    .see "For provisions relating to registration in relation to the taxes on gasoline and diesel fuel," "section 4101.",
    .see "For provisions relating to registration by dealers in distilled spirits, wines, and beer," "section 5124.",
    .see "For penalty for failure to register," "section 7272.",
    .see "For other penalties for failure to register with respect to wagering," "section 7262."]
 | .s7103 =>
   [.see "For bond where time to pay tax or deficiency has been extended," "section 6165.",
    .see "For bond to stay collection of a jeopardy assessment," "section 6863.",
    .see "For bond to stay assessment and collection prior to review of a Tax Court decision," "section 7485.",
    .see "For a bond to stay collection of a penalty assessed under section 6672," "section 6672(b).",
    .see "For bond in case of an election to postpone payment of estate tax where the value of a reversionary or remainder interest is included in the gross estate," "section 6165.",
    .see "For the release of the lien provided for in section 6325 by furnishing the Secretary a bond," "section 6325(a)(2).",
    .see "For bond to obtain release of perishable goods which have been seized under forfeiture proceeding," "section 7324(3).",
    .see "For bond to release perishable goods under levy," "section 6336.",
    .see "For bond executed by claimant of seized goods valued at $100,000 or less," "section 7325(3).",
    .see "For bond as a condition precedent to the allowance of the credit for accrued foreign taxes," "section 905(c).",
    .see "For bonds relating to alcohol and tobacco taxes," "generally subtitle E."]
 | .s7124 =>
   [.see "For criminal penalties for concealment of property, false statement, or falsifying and destroying records, in connection with any closing agreement, compromise, or offer of compromise," "section 7206."]
 | .s7328 =>
   [.see "For the issuance of certificates of probable cause relieving officers making seizures of responsibility for damages," "28 U. S. C. 2465.",
    .see "For provisions relating to forfeitures generally in connection with alcohol taxes," "chapter 51.",
    .see "For provisions relating to forfeitures generally in connection with tobacco taxes," "chapter 52.",
    .see "For provisions relating to forfeitures generally in connection with taxes on certain firearms," "chapter 53."]
 | .s7410 =>
   [.see "For provisions for collecting taxes in general," "chapter 64.",
    .see "For venue in a civil action for the collection of any tax," "section 1396 of Title 28 of the United States Code.",
    .see "For venue of a proceeding for the recovery of any fine, penalty, or forfeiture," "section 1395 of Title 28 of the United States Code."]
 | .s7437 =>
   [.see "For determination of amount of any tax, additions to tax, etc., in title 11 cases," "section 505 of title 11 of the United States Code.",
    .see "For exclusion of tax liability from discharge in cases under title 11 of the United States Code," "section 523 of such title 11.",
    .see "For recognition of tax liens in cases under title 11 of the United States Code," "sections 545 and 724 of such title 11.",
    .see "For collection of taxes in connection with plans for individuals with regular income in cases under title 11 of the United States Code," "section 1328 of such title 11.",
    .see "For provisions permitting the United States to be made party defendant in a proceeding in a State court for the foreclosure of a lien upon real estate where the United States may have claim upon the premises involved," "section 2410 of Title 28 of the United States Code.",
    .see "For priority of lien of the United States in case of insolvency," "section 3713(a) of title 31 , United States Code.",
    .see "For interest on judgments for overpayments," "section 2411(a) of Title 28 of the United States Code.",
    .see "For review of a Tax Court decision," "section 7482.",
    .see "For statute prohibiting suits to replevy property taken under revenue laws," "section 2463 of Title 28 of the United States Code."]
 | .s7465 =>
   [.see "For rules of burden of proof in transferee proceedings," "section 6902(a).",
    .see "For authority of Tax Court to prescribe rules by which a transferee of property of a taxpayer shall be entitled to examine books, records and other evidence," "section 6902(b)."]
 | .s7487 =>
   [.see "For nonreviewability of Tax Court decisions in small claims cases," "section 7463(b).",
    .see "For authority of the Tax Court to fix fees for transcript of records," "section 7474."]
 | .s7613 =>
   [.introduction "For inspection of books, papers, records, or other data in the case of",
    .see "Wagering," "section 4423.",
    .see "Alcohol, tobacco, and firearms taxes," "subtitle E.",
    .introduction "For provisions relating to",
    .see "Searches and seizures," "Rule 41 of the Federal Rules of Criminal Procedure.",
    .see "Issuance of search warrants with respect to subtitle E," "section 5557.",
    .see "Search warrants with respect to property used in violation of the internal revenue laws," "section 7302."]
 | .s7655 =>
   [.shared "For provisions imposing tax in possessions," "Chapter 2, relating to self-employment tax;" "Chapter 21, relating to the tax under the Federal Insurance Contributions Act.",
    .shared "For other provisions relating to possessions of the United States," "Section 931, relating to income tax on residents of Guam, American Samoa, or the Northern Mariana Islands;" "Section 933, relating to income tax on residents of Puerto Rico."]
 | .s9834 =>
   [.see "For the imposition of tax on any failure of a group health plan to meet the requirements of this chapter," "section 4980D."]
def Referral.sectionKey : Referral → String
 | .s5 => "US:5"
 | .s12 => "US:12"
 | .s37 => "US:37"
 | .s140 => "US:140"
 | .s153 => "US:153"
 | .s226 => "US:226"
 | .s878 => "US:878"
 | .s885 => "US:885"
 | .s1023 => "US:1023"
 | .s1063 => "US:1063"
 | .s1505 => "US:1505"
 | .s2046 => "US:2046"
 | .s4084 => "US:4084"
 | .s4227 => "US:4227"
 | .s4405 => "US:4405"
 | .s4414 => "US:4414"
 | .s4484 => "US:4484"
 | .s5003 => "US:5003"
 | .s5045 => "US:5045"
 | .s5068 => "US:5068"
 | .s5182 => "US:5182"
 | .s5216 => "US:5216"
 | .s5244 => "US:5244"
 | .s5403 => "US:5403"
 | .s5512 => "US:5512"
 | .s5558 => "US:5558"
 | .s5663 => "US:5663"
 | .s6040 => "US:6040"
 | .s6117 => "US:6117"
 | .s6207 => "US:6207"
 | .s6216 => "US:6216"
 | .s6327 => "US:6327"
 | .s6344 => "US:6344"
 | .s6422 => "US:6422"
 | .s6504 => "US:6504"
 | .s6515 => "US:6515"
 | .s6533 => "US:6533"
 | .s6612 => "US:6612"
 | .s6864 => "US:6864"
 | .s6904 => "US:6904"
 | .s7012 => "US:7012"
 | .s7103 => "US:7103"
 | .s7124 => "US:7124"
 | .s7328 => "US:7328"
 | .s7410 => "US:7410"
 | .s7437 => "US:7437"
 | .s7465 => "US:7465"
 | .s7487 => "US:7487"
 | .s7613 => "US:7613"
 | .s7655 => "US:7655"
 | .s9834 => "US:9834"
def pointer (k : Referral) (i : Option Nat) := showWhat k.parts i
theorem no_additional_rule (k : Referral) (i : Option Nat) (v : Located) :
 pointer k i=some v ↔
    v.independentEffect=false ∧
    queryRows (k.parts.flatMap PointerPart.printed) i=some v.citations :=
  every_location ..
/-- Local name of a printed § including the complete normalized body.
    An edition changing any word will fail the enrollment proof. -/
structure PageOf (key : Referral) where
  p : Paragraphs.Page
  identity : p.model.sectionVersion.key = key.sectionKey
  text : p.body.map Prod.snd = render key.parts

theorem word_by_word (k : Referral) (c : PageOf k) (i : Nat) :
    (pointer k i).isSome ↔ i < c.p.body.length := by
  simp only [pointer,valid_index,←c.text,List.length_map]
def listedPointer (x : Referral × Option Nat) := pointer x.1 x.2
theorem still_operative (x : Referral × Option Nat) (v : Located) :
  listedPointer x=some v ↔
     v.independentEffect=false ∧ queryRows (x.1.parts.flatMap PointerPart.printed) x.2=some v.citations ∧
     ∀ {R S : Type} (a b : List (Enactment R)) (f : S → R → S) (s : S),
        (a ++ seeRules v ++ b).foldl (step f) s = (a ++ b).foldl (step f) s := by
  rw [listedPointer,no_additional_rule]
  constructor
  · rintro ⟨no,h⟩;exact ⟨no,h,fun a b f s => at_any_point a b v f s⟩
  · rintro ⟨no,h,_⟩;exact ⟨no,h⟩
end TaxLaw.ConstructionLaw
