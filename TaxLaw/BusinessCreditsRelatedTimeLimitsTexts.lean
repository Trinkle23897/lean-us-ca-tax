import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.BusinessCreditsRelatedTimeLimitsLaw
open Lean

inductive Code where
  | selfEmploymentOverlap
  | prosecutionLimit
  | criminalReferences
  | urgentIncome
  | urgentPolitical
  | deficiencyJeopardy
  | jeopardyOtherTax
  | jeopardyBond
  | unknownCashOwner
  | receiverDeficiency
  | receiverRemainder
  | stampDesign
  | stampProvision
  | stampCustody
  | redeemStamps
  | stampChapter
  | foreignCoupons
  | businessRegister
  | registrationRoutes
  | securityForm
  | bondRoutes
  | transfereePeriods
  | transfereeCourt
  | actingFiduciary
  | executorLiability
  | closingFederal
  | compromiseFederal
  | appealsProcess
  | revenueOffense7205
  | revenueOffense7206
  | revenueOffense7208
  | revenueOffense7211
  | revenueOffense7212
  | revenueOffense7213
  | revenueOffense7214
  | revenueOffense7215
  | revenueOffense7216
  | revenueOffense7217
  | revenueOffense7271
  | revenueOffense7272
  | revenueOffense7275
  | revenueOffense7213A
  | relatedProperty
  | fraudulentProperty
  | forfeitureAction
  | perishableSale
  | smallForfeiture
  | forfeitureRoutes
  | fraudSale
  | passportAction
  | districtMatter
  | districtLien
  | preparerInjunction
  | promoterInjunction
  | politicalInjunction
  | enforcementVenue
  | restraintBar
  | officialRefund
  | immediateJudicialReview
  | actionLinks
  | damagesForDisclosure
  | unreleasedLienDamages
  | damagesAgainstIRS
  | fraudInformationCase
  | improperTrade
  | damagesAgainstContractor
  | refundCourtCase
  | publicLienSale
  | nondebtorRelief
  | organizationPetition
  | workerPetition
  | retirementPetition
  | giftPetition
  | interestPetition
  | estatePaymentPetition
  | federalTaxCosts
  | petitionOffice
  | fraudPetitionProof
  | witnessTestimony
  | witnessPayment
  | deficiencyRecordOrder
  | divisionReportReview
  | publicRecordOrder
  | smallProcedure
  | transfereeEvidence
  | judicialInquiry
  | courtPersonnel
  | annualPracticeFee
  | credibleProof
  | conferenceFee
  | finalityOfAppeal
  | appealVenue
  | stayingSecurity
  | securityLinks
  | judicialMembers
  | judicialQuorum
  | regularJudicialPay
  | specialAssignments
  | specialJudicialPay
  | taxJudicialSurvivors
  | trustMoney
  | deemedDelivery
  | personalPropertyResale
  | governmentLand
  | bankAbatement
  | separateTrustDeposit
  | filmReproduction
  | appraisalReply
  | remainderFactor
  | interviewGuarantees
  | noticeDetails
  | advisorCommunications
  | qualifiedShipFunds
  | section444Deposit
  | federalBudgetGraphs
  | clinicGrants
  | serviceFees
  | identityNotices
  | volunteerGrants
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .selfEmploymentOverlap => "US:6521"
  | .prosecutionLimit => "US:6531"
  | .criminalReferences => "US:6533"
  | .urgentIncome => "US:6851"
  | .urgentPolitical => "US:6852"
  | .deficiencyJeopardy => "US:6861"
  | .jeopardyOtherTax => "US:6862"
  | .jeopardyBond => "US:6863"
  | .unknownCashOwner => "US:6867"
  | .receiverDeficiency => "US:6871"
  | .receiverRemainder => "US:6873"
  | .stampDesign => "US:6801"
  | .stampProvision => "US:6802"
  | .stampCustody => "US:6803"
  | .redeemStamps => "US:6805"
  | .stampChapter => "US:6808"
  | .foreignCoupons => "US:7001"
  | .businessRegister => "US:7011"
  | .registrationRoutes => "US:7012"
  | .securityForm => "US:7101"
  | .bondRoutes => "US:7103"
  | .transfereePeriods => "US:6901"
  | .transfereeCourt => "US:6902"
  | .actingFiduciary => "US:6903"
  | .executorLiability => "US:6905"
  | .closingFederal => "US:7121"
  | .compromiseFederal => "US:7122"
  | .appealsProcess => "US:7123"
  | .revenueOffense7205 => "US:7205"
  | .revenueOffense7206 => "US:7206"
  | .revenueOffense7208 => "US:7208"
  | .revenueOffense7211 => "US:7211"
  | .revenueOffense7212 => "US:7212"
  | .revenueOffense7213 => "US:7213"
  | .revenueOffense7214 => "US:7214"
  | .revenueOffense7215 => "US:7215"
  | .revenueOffense7216 => "US:7216"
  | .revenueOffense7217 => "US:7217"
  | .revenueOffense7271 => "US:7271"
  | .revenueOffense7272 => "US:7272"
  | .revenueOffense7275 => "US:7275"
  | .revenueOffense7213A => "US:7213A"
  | .relatedProperty => "US:7301"
  | .fraudulentProperty => "US:7303"
  | .forfeitureAction => "US:7323"
  | .perishableSale => "US:7324"
  | .smallForfeiture => "US:7325"
  | .forfeitureRoutes => "US:7328"
  | .fraudSale => "US:7341"
  | .passportAction => "US:7345"
  | .districtMatter => "US:7402"
  | .districtLien => "US:7403"
  | .preparerInjunction => "US:7407"
  | .promoterInjunction => "US:7408"
  | .politicalInjunction => "US:7409"
  | .enforcementVenue => "US:7410"
  | .restraintBar => "US:7421"
  | .officialRefund => "US:7423"
  | .immediateJudicialReview => "US:7429"
  | .actionLinks => "US:7437"
  | .damagesForDisclosure => "US:7431"
  | .unreleasedLienDamages => "US:7432"
  | .damagesAgainstIRS => "US:7433"
  | .fraudInformationCase => "US:7434"
  | .improperTrade => "US:7435"
  | .damagesAgainstContractor => "US:7433A"
  | .refundCourtCase => "US:7422"
  | .publicLienSale => "US:7425"
  | .nondebtorRelief => "US:7426"
  | .organizationPetition => "US:7428"
  | .workerPetition => "US:7436"
  | .retirementPetition => "US:7476"
  | .giftPetition => "US:7477"
  | .interestPetition => "US:7478"
  | .estatePaymentPetition => "US:7479"
  | .federalTaxCosts => "US:7430"
  | .petitionOffice => "US:7451"
  | .fraudPetitionProof => "US:7454"
  | .witnessTestimony => "US:7456"
  | .witnessPayment => "US:7457"
  | .deficiencyRecordOrder => "US:7459"
  | .divisionReportReview => "US:7460"
  | .publicRecordOrder => "US:7461"
  | .smallProcedure => "US:7463"
  | .transfereeEvidence => "US:7465"
  | .judicialInquiry => "US:7466"
  | .courtPersonnel => "US:7471"
  | .annualPracticeFee => "US:7475"
  | .credibleProof => "US:7491"
  | .conferenceFee => "US:7470A"
  | .finalityOfAppeal => "US:7481"
  | .appealVenue => "US:7482"
  | .stayingSecurity => "US:7485"
  | .securityLinks => "US:7487"
  | .judicialMembers => "US:7443"
  | .judicialQuorum => "US:7444"
  | .regularJudicialPay => "US:7447"
  | .specialAssignments => "US:7443A"
  | .specialJudicialPay => "US:7447A"
  | .taxJudicialSurvivors => "US:7448"
  | .trustMoney => "US:7501"
  | .deemedDelivery => "US:7502"
  | .personalPropertyResale => "US:7505"
  | .governmentLand => "US:7506"
  | .bankAbatement => "US:7507"
  | .separateTrustDeposit => "US:7512"
  | .filmReproduction => "US:7513"
  | .appraisalReply => "US:7517"
  | .remainderFactor => "US:7520"
  | .interviewGuarantees => "US:7521"
  | .noticeDetails => "US:7522"
  | .advisorCommunications => "US:7525"
  | .qualifiedShipFunds => "US:7518"
  | .section444Deposit => "US:7519"
  | .federalBudgetGraphs => "US:7523"
  | .clinicGrants => "US:7526"
  | .serviceFees => "US:7528"
  | .identityNotices => "US:7529"
  | .volunteerGrants => "US:7526A"

def Code.words : Code → List String
  -- US:6521
  | .selfEmploymentOverlap =>
    ["In the case of the tax imposed by chapter 2 (relating to tax on self-employment income) and the tax imposed by section 3101 (relating to tax on employees under the Federal Insurance Contributions Act)—",
    "If an amount is erroneously treated as self-employment income, or if an amount is erroneously treated as wages, and",
    "If the correction of the error would require an assessment of one such tax and the refund or credit of the other tax, and",
    "If at any time the correction of the error is authorized as to one such tax but is prevented as to the other tax by any law or rule of law (other than section 7122, relating to compromises),",
    "then, if the correction authorized is made, the amount of the assessment, or the amount of the credit or refund, as the case may be, authorized as to the one tax shall be reduced by the amount of the credit or refund, or the amount of the assessment, as the case may be, which would be required with respect to such other tax for the correction of the error if such credit or refund, or such assessment, of such other tax were not prevented by any law or rule of law (other than section 7122, relating to compromises).",
    "For purposes of subsection (a), the terms “self-employment income” and “wages” shall have the same meaning as when used in section 1402(b)."]
  -- US:6531
  | .prosecutionLimit =>
    ["No person shall be prosecuted, tried, or punished for any of the various offenses arising under the internal revenue laws unless the indictment is found or the information instituted within 3 years next after the commission of the offense, except that the period of limitation shall be 6 years—",
    "for offenses involving the defrauding or attempting to defraud the United States or any agency thereof, whether by conspiracy or not, and in any manner;",
    "for the offense of willfully attempting in any manner to evade or defeat any tax or the payment thereof;",
    "for the offense of willfully aiding or assisting in, or procuring, counseling, or advising, the preparation or presentation under, or in connection with any matter arising under, the internal revenue laws, of a false or fraudulent return, affidavit, claim, or document (whether or not such falsity or fraud is with the knowledge or consent of the person authorized or required to present such return, affidavit, claim, or document);",
    "for the offense of willfully failing to pay any tax, or make any return (other than a return required under authority of part III of subchapter A of chapter 61) at the time or times required by law or regulations;",
    "for offenses described in sections 7206(1) and 7207 (relating to false statements and fraudulent documents);",
    "for the offense described in section 7212(a) (relating to intimidation of officers and employees of the United States);",
    "for offenses described in section 7214(a) committed by officers and employees of the United States; and",
    "for offenses arising under section 371 of Title 18 of the United States Code, where the object of the conspiracy is to attempt in any manner to evade or defeat any tax or the payment thereof.",
    "The time during which the person committing any of the various offenses arising under the internal revenue laws is outside the United States or is a fugitive from justice within the meaning of section 3290 of Title 18 of the United States Code, shall not be taken as any part of the time limited by law for the commencement of such proceedings. (The preceding sentence shall also be deemed an amendment to section 3748(a) of the Internal Revenue Code of 1939, and shall apply in lieu of the sentence in section 3748(a) which relates to the time during which a person committing an offense is absent from the district wherein the same is committed, except that such amendment shall apply only if the period of limitations under section 3748 would, without the application of such amendment, expire more than 3 years after the date of enactment of this title, and except that such period shall not, with the application of this amendment, expire prior to the date which is 3 years after the date of enactment of this title.) Where a complaint is instituted before a commissioner of the United States within the period above limited, the time shall be extended until the date which is 9 months after the date of the making of the complaint before the commissioner of the United States. For the purpose of determining the periods of limitation on criminal prosecutions, the rules of section 6513 shall be applicable."]
  -- US:6533
  | .criminalReferences =>
    ["For period of limitation in respect of civil actions for fines, penalties, and forfeitures, see section 2462 of Title 28 of the United States Code.",
    "For extensions of time by reason of armed service in a combat zone, see section 7508.",
    "For suspension of running of statute until 3 years after termination of hostilities, see section 3287 of Title 18 ."]
  -- US:6851
  | .urgentIncome =>
    ["If the Secretary finds that a taxpayer designs quickly to depart from the United States or to remove his property therefrom, or to conceal himself or his property therein, or to do any other act (including in the case of a corporation distributing all or a part of its assets in liquidation or otherwise) tending to prejudice or to render wholly or partially ineffectual proceedings to collect the income tax for the current or the immediately preceding taxable year unless such proceeding be brought without delay, the Secretary shall immediately make a determination of tax for the current taxable year or for the preceding taxable year, or both, as the case may be, and notwithstanding any other provision of law, such tax shall become immediately due and payable. The Secretary shall immediately assess the amount of the tax so determined (together with all interest, additional amounts, and additions to the tax provided by law) for the current taxable year or such preceding taxable year, or both, as the case may be, and shall cause notice of such determination and assessment to be given the taxpayer, together with a demand for immediate payment of such tax.",
    "In the case of a current taxable year, the Secretary shall determine the tax for the period beginning on the first day of such current taxable year and ending on the date of the determination under paragraph (1) as though such period were a taxable year of the taxpayer, and shall take into account any prior determination made under this subsection with respect to such current taxable year.",
    "Any amounts collected as a result of any assessments under this subsection shall, to the extent thereof, be treated as a payment of tax for such taxable year.",
    "This section shall not authorize any assessment of tax for the preceding taxable year which is made after the due date of the taxpayer’s return for such taxable year (determined with regard to any extensions).",
    "If an assessment of tax is made under the authority of subsection (a), the Secretary shall mail a notice under section 6212(a) for the taxpayer’s full taxable year (determined without regard to any action taken under subsection (a)) with respect to which such assessment was made within 60 days after the later of (i) the due date of the taxpayer’s return for such taxable year (determined with regard to any extensions), or (ii) the date such taxpayer files such return. Such deficiency may be in an amount greater or less than the amount assessed under subsection (a).",
    "In the case of a citizen of the United States or of a possession of the United States about to depart from the United States, the Secretary may, at his discretion, waive any or all of the requirements placed on the taxpayer by this section.",
    "Subject to such exceptions as may, by regulations, be prescribed by the Secretary—",
    "No alien shall depart from the United States unless he first procures from the Secretary a certificate that he has complied with all the obligations imposed upon him by the income tax laws.",
    "Payment of taxes shall not be enforced by any proceedings under the provisions of this section prior to the expiration of the time otherwise allowed for paying such taxes if, in the case of an alien about to depart from the United States, the Secretary determines that the collection of the tax will not be jeopardized by the departure of the alien.",
    "The provisions of section 6861(f) (relating to collection of unpaid amounts) and 6861(g) (relating to abatement if jeopardy does not exist) shall apply with respect to any assessment made under subsection (a).",
    "For provisions permitting immediate levy in case of jeopardy, see section 6331(a).",
    "For provisions relating to the review of jeopardy, see section 7429."]
  -- US:6852
  | .urgentPolitical =>
    ["If the Secretary finds that—",
    "a section 501(c)(3) organization has made political expenditures, and",
    "such expenditures constitute a flagrant violation of the prohibition against making political expenditures,",
    "the Secretary shall immediately make a determination of any income tax payable by such organization for the current or immediately preceding taxable year, or both, and shall immediately make a determination of any tax payable under section 4955 by such organization or any manager thereof with respect to political expenditures during the current or preceding taxable year, or both. Notwithstanding any other provision of law, any such tax shall become immediately due and payable. The Secretary shall immediately assess the amount of tax so determined (together with all interest, additional amounts, and additions to the tax provided by law) for the current year or the preceding taxable year, or both, and shall cause notice of such determination and assessment to be given to the organization or any manager thereof, as the case may be, together with a demand for immediate payment of such tax.",
    "In the case of a current taxable year, the Secretary shall determine the taxes for the period beginning on the 1st day of such current taxable year and ending on the date of the determination under paragraph (1) as though such period were a taxable year of the organization, and shall take into account any prior determination made under this subsection with respect to such current taxable year.",
    "Any amounts collected as a result of any assessments under this subsection shall, to the extent thereof, be treated as a payment of income tax for such taxable year, or tax under section 4955 with respect to the expenditure, as the case may be.",
    "This section shall not authorize any assessment of tax for the preceding taxable year which is made after the due date of the organization’s return for such taxable year (determined with regard to any extensions).",
    "For purposes of this section, the terms “section 501(c)(3) organization”, “political expenditure”, and “organization manager” have the respective meanings given to such terms by section 4955.",
    "The provisions of sections 6851(b), 6861(f), and 6861(g) shall apply with respect to any assessment made under subsection (a), except that determinations under section 6861(g) shall be made on the basis of whether the requirements of subsection (a)(1)(B) of this section are met in lieu of whether jeopardy exists."]
  -- US:6861
  | .deficiencyJeopardy =>
    ["If the Secretary believes that the assessment or collection of a deficiency, as defined in section 6211, will be jeopardized by delay, he shall, notwithstanding the provisions of section 6213(a), immediately assess such deficiency (together with all interest, additional amounts, and additions to the tax provided for by law), and notice and demand shall be made by the Secretary for the payment thereof.",
    "If the jeopardy assessment is made before any notice in respect of the tax to which the jeopardy assessment relates has been mailed under section 6212(a), then the Secretary shall mail a notice under such subsection within 60 days after the making of the assessment.",
    "The jeopardy assessment may be made in respect of a deficiency greater or less than that notice of which has been mailed to the taxpayer, despite the provisions of section 6212(c) prohibiting the determination of additional deficiencies, and whether or not the taxpayer has theretofore filed a petition with the Tax Court. The Secretary may, at any time before the decision of the Tax Court is rendered, abate such assessment, or any unpaid portion thereof, to the extent that he believes the assessment to be excessive in amount. The Secretary shall notify the Tax Court of the amount of such assessment, or abatement, if the petition is filed with the Tax Court before the making of the assessment or is subsequently filed, and the Tax Court shall have jurisdiction to redetermine the entire amount of the deficiency and of all amounts assessed at the same time in connection therewith.",
    "If the jeopardy assessment is made after the decision of the Tax Court is rendered, such assessment may be made only in respect of the deficiency determined by the Tax Court in its decision.",
    "A jeopardy assessment may not be made after the decision of the Tax Court has become final or after the taxpayer has filed a petition for review of the decision of the Tax Court.",
    "When the petition has been filed with the Tax Court and when the amount which should have been assessed has been determined by a decision of the Tax Court which has become final, then any unpaid portion, the collection of which has been stayed by bond as provided in section 6863(b) shall be collected as part of the tax upon notice and demand from the Secretary, and any remaining portion of the assessment shall be abated. If the amount already collected exceeds the amount determined as the amount which should have been assessed, such excess shall be credited or refunded to the taxpayer as provided in section 6402, without the filing of claim therefor. If the amount determined as the amount which should have been assessed is greater than the amount actually assessed, then the difference shall be assessed and shall be collected as part of the tax upon notice and demand from the Secretary.",
    "The Secretary may abate the jeopardy assessment if he finds that jeopardy does not exist. Such abatement may not be made after a decision of the Tax Court in respect of the deficiency has been rendered or, if no petition is filed with the Tax Court, after the expiration of the period for filing such petition. The period of limitation on the making of assessments and levy or a proceeding in court for collection, in respect of any deficiency, shall be determined as if the jeopardy assessment so abated had not been made, except that the running of such period shall in any event be suspended for the period from the date of such jeopardy assessment until the expiration of the 10th day after the day on which such jeopardy assessment is abated.",
    "For the effect of the furnishing of security for payment, see section 6863.",
    "For provision permitting immediate levy in case of jeopardy, see section 6331(a)."]
  -- US:6862
  | .jeopardyOtherTax =>
    ["If the Secretary believes that the collection of any tax (other than income tax, estate tax, gift tax, and the excise taxes imposed by chapters 41, 42, 43, and 44) under any provision of the internal revenue laws will be jeopardized by delay, he shall, whether or not the time otherwise prescribed by law for making return and paying such tax has expired, immediately assess such tax (together with all interest, additional amounts, and additions to the tax provided for by law). Such tax, additions to the tax, and interest shall thereupon become immediately due and payable, and immediate notice and demand shall be made by the Secretary for the payment thereof.",
    "For provision permitting immediate levy in case of jeopardy, see section 6331(a)."]
  -- US:6863
  | .jeopardyBond =>
    ["When an assessment has been made under section 6851, 6852, 6861 or 6862, the collection of the whole or any amount of such assessment may be stayed by filing with the Secretary, within such time as may be fixed by regulations prescribed by the Secretary, a bond in an amount equal to the amount as to which the stay is desired, conditioned upon the payment of the amount (together with interest thereon) the collection of which is stayed, at the time at which, but for the making of such assessment, such amount would be due. Upon the filing of the bond the collection of so much of the amount assessed as is covered by the bond shall be stayed. The taxpayer shall have the right to waive such stay at any time in respect of the whole or any part of the amount covered by the bond, and if as a result of such waiver any part of the amount covered by the bond is paid, then the bond shall, at the request of the taxpayer, be proportionately reduced. If any portion of such assessment is abated, the bond shall, at the request of the taxpayer, be proportionately reduced.",
    "In the case of taxes subject to the jurisdiction of the Tax Court—",
    "If the bond is given before the taxpayer has filed his petition under section 6213(a), the bond shall contain a further condition that if a petition is not filed within the period provided in such section, then the amount, the collection of which is stayed by the bond, will be paid on notice and demand at any time after the expiration of such period, together with interest thereon from the date of the jeopardy notice and demand to the date of notice and demand under this paragraph.",
    "The bond shall be conditioned upon the payment of so much of such assessment (collection of which is stayed by the bond) as is not abated by a decision of the Tax Court which has become final. If the Tax Court determines that the amount assessed is greater than the amount which should have been assessed, then when the decision of the Tax Court is rendered the bond shall, at the request of the taxpayer, be proportionately reduced.",
    "Where, notwithstanding the provisions of section 6213(a), an assessment has been made under section 6851, 6852, or 6861, the property seized for the collection of the tax shall not be sold—",
    "before the expiration of the periods described in subsection (c)(1)(A) and (B),",
    "before the issuance of the notice of deficiency described in section 6851(b) or 6861(b), and the expiration of the period provided in section 6213(a) for filing a petition with the Tax Court, and",
    "if a petition is filed with the Tax Court (whether before or after the making of such assessment), before the expiration of the period during which the assessment of the deficiency would be prohibited if neither sections 6851(a), 6852(a), nor 6861(a) were applicable.",
    "Clauses (ii) and (iii) shall not apply in the case of a termination assessment under section 6851 if the taxpayer does not file a return for the taxable year by the due date (determined with regard to any extensions).",
    "Such property may be sold if—",
    "the taxpayer consents to the sale,",
    "the Secretary determines that the expenses of conservation and maintenance will greatly reduce the net proceeds, or",
    "the property is of the type described in section 6336.",
    "If, but for the application of subparagraph (B), a sale would be prohibited by subparagraph (A)(iii), then the Tax Court shall have jurisdiction to review the Secretary’s determination under subparagraph (B) that the property may be sold. Such review may be commenced upon motion by either the Secretary or the taxpayer. An order of the Tax Court disposing of a motion under this paragraph shall be reviewable in the same manner as a decision of the Tax Court.",
    "Where a jeopardy assessment has been made under section 6862(a), the property seized for the collection of the tax shall not be sold—",
    "if a civil action is commenced in accordance with section 7429(b), on or before the day on which the district court judgment in such action becomes final, or",
    "if subparagraph (A) does not apply, before the day after the expiration of the period provided in section 7429(a) for requesting an administrative review, and if such review is requested, before the day after the expiration of the period provided in section 7429(b), for commencing an action in the district court.",
    "With respect to any property described in paragraph (1), the exceptions provided by subsection (b)(3)(B) shall apply."]
  -- US:6867
  | .unknownCashOwner =>
    ["If the individual who is in physical possession of cash in excess of $10,000 does not claim such cash—",
    "as his, or",
    "as belonging to another person whose identity the Secretary can readily ascertain and who acknowledges ownership of such cash,",
    "then, for purposes of sections 6851 and 6861, it shall be presumed that such cash represents gross income of a single individual for the taxable year in which the possession occurs, and that the collection of tax will be jeopardized by delay.",
    "In the case of any assessment resulting from the application of subsection (a)—",
    "the entire amount of the cash shall be treated as taxable income for the taxable year in which the possession occurs,",
    "such income shall be treated as taxable at the highest rate of tax specified in section 1, and",
    "except as provided in subsection (c), the possessor of the cash shall be treated (solely with respect to such cash) as the taxpayer for purposes of chapters 63 and 64 and section 7429(a)(1).",
    "If, after an assessment resulting from the application of subsection (a), such assessment is abated and replaced by an assessment against the owner of the cash, such later assessment shall be treated for purposes of all laws relating to lien, levy and collection as relating back to the date of the original assessment.",
    "For purposes of this section—",
    "The term “cash” includes any cash equivalent.",
    "The term “cash equivalent” means—",
    "foreign currency,",
    "any bearer obligation, and",
    "any medium of exchange which—",
    "is of a type which has been frequently used in illegal activities, and",
    "is specified as a cash equivalent for purposes of this part in regulations prescribed by the Secretary.",
    "Any cash equivalent shall be taken into account—",
    "in the case of a bearer obligation, at its face amount, and",
    "in the case of any other cash equivalent, at its fair market value."]
  -- US:6871
  | .receiverDeficiency =>
    ["On the appointment of a receiver for the taxpayer in any receivership proceeding before any court of the United States or of any State or of the District of Columbia, any deficiency (together with all interest, additional amounts, and additions to the tax provided by law) determined by the Secretary in respect of a tax imposed by subtitle A or B or by chapter 41, 42, 43, or 44 on such taxpayer may, despite the restrictions imposed by section 6213(a) on assessments, be immediately assessed if such deficiency has not theretofore been assessed in accordance with law.",
    "Any deficiency (together with all interest, additional amounts, and additions to the tax provided by law) determined by the Secretary in respect of a tax imposed by subtitle A or B or by chapter 41, 42, 43, or 44 on—",
    "the debtor’s estate in a case under title 11 of the United States Code, or",
    "the debtor, but only if liability for such tax has become res judicata pursuant to a determination in a case under title 11 of the United States Code,",
    "may, despite the restrictions imposed by section 6213(a) on assessments, be immediately assessed if such deficiency has not theretofore been assessed in accordance with law.",
    "In the case of a tax imposed by subtitle A or B or by chapter 41, 42, 43, or 44—",
    "claims for the deficiency and for interest, additional amounts, and additions to the tax may be presented, for adjudication in accordance with law, to the court before which the receivership proceeding (or the case under title 11 of the United States Code) is pending, despite the pendency of proceedings for the redetermination of the deficiency pursuant to a petition to the Tax Court; but",
    "in the case of a receivership proceeding, no petition for any such redetermination shall be filed with the Tax Court after the appointment of the receiver."]
  -- US:6873
  | .receiverRemainder =>
    ["Any portion of a claim for taxes allowed in a receivership proceeding which is unpaid shall be paid by the taxpayer upon notice and demand from the Secretary after the termination of such proceeding.",
    "For suspension of running of period of limitations on collection, see section 6503(b).",
    "For extension of time for payment, see section 6161(c)."]
  -- US:6801
  | .stampDesign =>
    ["The Secretary may establish, and from time to time alter, renew, replace, or change the form, style, character, material, and device of any stamp, mark, or label under any provision of the laws relating to internal revenue.",
    "The Secretary shall prepare and distribute all the instructions, regulations, directions, forms, blanks, and stamps; and shall provide proper and sufficient adhesive stamps and other stamps or dies for expressing and denoting the several stamp taxes."]
  -- US:6802
  | .stampProvision =>
    ["The Secretary shall furnish, without prepayment, to—",
    "The Postmaster General a suitable quantity of adhesive stamps, coupons, tickets, or such other devices as may be prescribed by the Secretary pursuant to section 6302(b) or this chapter, to be distributed to, and kept on sale by, the various postmasters in the United States in all post offices of the first and second classes, and such post offices of the third and fourth classes as—",
    "are located in county seats, or",
    "are certified by the Secretary to the Postmaster General as necessary;",
    "Any designated depositary of the United States a suitable quantity of adhesive stamps to be kept on sale by such designated depositary."]
  -- US:6803
  | .stampCustody =>
    ["In cases coming within the provisions of paragraph (2) of section 6802, the Secretary may require a bond, with sufficient sureties, in a sum to be fixed by the Secretary, conditioned for the faithful return, whenever so required, of all quantities or amounts undisposed of and for the payment monthly for all quantities or amounts sold or not remaining on hand.",
    "The Secretary may from time to time make such regulations as he may find necessary to insure the safekeeping or prevent the illegal use of all adhesive stamps referred to in paragraph (2) of section 6802."]
  -- US:6805
  | .redeemStamps =>
    ["The Secretary, subject to regulations prescribed by him, may, upon receipt of satisfactory evidence of the facts, make allowance for or redeem such of the stamps, issued under authority of any internal revenue law, as may have been spoiled, destroyed, or rendered useless or unfit for the purpose intended, or for which the owner may have no use.",
    "Such allowance or redemption may be made, either by giving other stamps in lieu of the stamps so allowed for or redeemed, or by refunding the amount or value to the owner thereof, deducting therefrom, in case of repayment, the percentage, if any, allowed to the purchaser thereof; but no allowance or redemption shall be made in any case until the stamps so spoiled or rendered useless shall have been returned to the Secretary, or until satisfactory proof has been made showing the reason why the same cannot be returned; or, if so required by the Secretary, when the person presenting the same cannot satisfactorily trace the history of said stamps from their issuance to the presentation of his claim as aforesaid.",
    "No claim for the redemption of, or allowance for, stamps shall be allowed under this section unless presented within 3 years after the purchase of such stamps from the Government.",
    "The findings of fact in and the decision of the Secretary upon the merits of any claim presented under or authorized by this section shall, in the absence of fraud or mistake in mathematical calculation, be final and not subject to revision by any accounting officer."]
  -- US:6808
  | .stampChapter =>
    ["For special provisions on stamps relating to—",
    "Distilled spirits and fermented liquors, see chapter 51.",
    "Machine guns and short-barrelled firearms, see chapter 53.",
    "Tobacco, snuff, cigars and cigarettes, see chapter 52."]
  -- US:7001
  | .foreignCoupons =>
    ["All persons undertaking as a matter of business or for profit the collection of foreign payments of interest or dividends by means of coupons, checks, or bills of exchange shall obtain a license from the Secretary and shall be subject to such regulations enabling the Government to obtain the information required under subtitle A (relating to income taxes) as the Secretary shall prescribe.",
    "For penalty for failure to obtain the license provided for in this section, see section 7231."]
  -- US:7011
  | .businessRegister =>
    ["Every person engaged in any trade or business on which a special tax is imposed by law shall register with the Secretary his name or style, place of residence, trade or business, and the place where such trade or business is to be carried on. In case of a firm or company, the names of the several persons constituting the same, and the places of residence, shall be so registered.",
    "Any person exempted under the provisions of section 4905 from the payment of a special tax, shall register with the Secretary in accordance with regulations prescribed by the Secretary."]
  -- US:7012
  | .registrationRoutes =>
    ["For provisions relating to registration in connection with firearms, see sections 5802, 5841, and 5861.",
    "For special rules with respect to registration by persons engaged in receiving wagers, see section 4412.",
    "For provisions relating to registration in relation to the taxes on gasoline and diesel fuel, see section 4101.",
    "For provisions relating to registration by dealers in distilled spirits, wines, and beer, see section 5124.",
    "For penalty for failure to register, see section 7272.",
    "For other penalties for failure to register with respect to wagering, see section 7262."]
  -- US:7101
  | .securityForm =>
    ["Whenever, pursuant to the provisions of this title (other than section 7485), or rules or regulations prescribed under authority of this title, a person is required to furnish a bond or security—",
    "Such bond or security shall be in such form and with such surety or sureties as may be prescribed by regulations issued by the Secretary.",
    "The person required to furnish such bond or security may, in lieu thereof, deposit bonds or notes of the United States as provided in section 9303 of title 31 , United States Code."]
  -- US:7103
  | .bondRoutes =>
    ["For bond where time to pay tax or deficiency has been extended, see section 6165.",
    "For bond to stay collection of a jeopardy assessment, see section 6863.",
    "For bond to stay assessment and collection prior to review of a Tax Court decision, see section 7485.",
    "For a bond to stay collection of a penalty assessed under section 6672, see section 6672(b).",
    "For bond in case of an election to postpone payment of estate tax where the value of a reversionary or remainder interest is included in the gross estate, see section 6165.",
    "For the release of the lien provided for in section 6325 by furnishing the Secretary a bond, see section 6325(a)(2).",
    "For bond to obtain release of perishable goods which have been seized under forfeiture proceeding, see section 7324(3).",
    "For bond to release perishable goods under levy, see section 6336.",
    "For bond executed by claimant of seized goods valued at $100,000 or less, see section 7325(3).",
    "For bond as a condition precedent to the allowance of the credit for accrued foreign taxes, see section 905(c).",
    "For bonds relating to alcohol and tobacco taxes, see generally subtitle E."]
  -- US:6901
  | .transfereePeriods =>
    ["The amounts of the following liabilities shall, except as hereinafter in this section provided, be assessed, paid, and collected in the same manner and subject to the same provisions and limitations as in the case of the taxes with respect to which the liabilities were incurred:",
    "The liability, at law or in equity, of a transferee of property—",
    "of a taxpayer in the case of a tax imposed by subtitle A (relating to income taxes),",
    "of a decedent in the case of a tax imposed by chapter 11 (relating to estate taxes), or",
    "of a donor in the case of a tax imposed by chapter 12 (relating to gift taxes),",
    "in respect of the tax imposed by subtitle A or B.",
    "The liability of a fiduciary under section 3713(b) of title 31 , United States Code, in respect of the payment of any tax described in subparagraph (A) from the estate of the taxpayer, the decedent, or the donor, as the case may be.",
    "The liability, at law or in equity of a transferee of property of any person liable in respect of any tax imposed by this title (other than a tax imposed by subtitle A or B), but only if such liability arises on the liquidation of a partnership or corporation, or on a reorganization within the meaning of section 368(a).",
    "Any liability referred to in subsection (a) may be either as to the amount of tax shown on a return or as to any deficiency or underpayment of any tax.",
    "The period of limitations for assessment of any such liability of a transferee or a fiduciary shall be as follows:",
    "In the case of the liability of an initial transferee, within 1 year after the expiration of the period of limitation for assessment against the transferor;",
    "In the case of the liability of a transferee of a transferee, within 1 year after the expiration of the period of limitation for assessment against the preceding transferee, but not more than 3 years after the expiration of the period of limitation for assessment against the initial transferor;",
    "except that if, before the expiration of the period of limitation for the assessment of the liability of the transferee, a court proceeding for the collection of the tax or liability in respect thereof has been begun against the initial transferor or the last preceding transferee, respectively, then the period of limitation for assessment of the liability of the transferee shall expire 1 year after the return of execution in the court proceeding.",
    "In the case of the liability of a fiduciary, not later than 1 year after the liability arises or not later than the expiration of the period for collection of the tax in respect of which such liability arises, whichever is the later.",
    "If before the expiration of the time prescribed in subsection (c) for the assessment of the liability, the Secretary and the transferee or fiduciary have both consented in writing to its assessment after such time, the liability may be assessed at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon. For the purpose of determining the period of limitation on credit or refund to the transferee or fiduciary of overpayments of tax made by such transferee or fiduciary or overpayments of tax made by the transferor of which the transferee or fiduciary is legally entitled to credit or refund, such agreement and any extension thereof shall be deemed an agreement and extension thereof referred to in section 6511(c).",
    "If the agreement is executed after the expiration of the period of limitation for assessment against the taxpayer with reference to whom the liability of such transferee or fiduciary arises, then in applying the limitations under section 6511(c) on the amount of the credit or refund, the periods specified in section 6511(b)(2) shall be increased by the period from the date of such expiration to the date of the agreement.",
    "For purposes of this section, if any person is deceased, or is a corporation which has terminated its existence, the period of limitation for assessment against such person shall be the period that would be in effect had death or termination of existence not occurred.",
    "The running of the period of limitations upon the assessment of the liability of a transferee or fiduciary shall, after the mailing to the transferee or fiduciary of the notice provided for in section 6212 (relating to income, estate, and gift taxes), be suspended for the period during which the Secretary is prohibited from making the assessment in respect of the liability of the transferee or fiduciary (and in any event, if a proceeding in respect of the liability is placed on the docket of the Tax Court, until the decision of the Tax Court becomes final), and for 60 days thereafter.",
    "In the absence of notice to the Secretary under section 6903 of the existence of a fiduciary relationship, any notice of liability enforceable under this section required to be mailed to such person, shall, if mailed to the person subject to the liability at his last known address, be sufficient for purposes of this title, even if such person is deceased, or is under a legal disability, or, in the case of a corporation, has terminated its existence.",
    "As used in this section, the term “transferee” includes donee, heir, legatee, devisee, and distributee, and with respect to estate taxes, also includes any person who, under section 6324(a)(2), is personally liable for any part of such tax.",
    "For extensions of time by reason of armed service in a combat zone, see section 7508."]
  -- US:6902
  | .transfereeCourt =>
    ["In proceedings before the Tax Court the burden of proof shall be upon the Secretary to show that a petitioner is liable as a transferee of property of a taxpayer, but not to show that the taxpayer was liable for the tax.",
    "Upon application to the Tax Court, a transferee of property of a taxpayer shall be entitled, under rules prescribed by the Tax Court, to a preliminary examination of books, papers, documents, correspondence, and other evidence of the taxpayer or a preceding transferee of the taxpayer’s property, if the transferee making the application is a petitioner before the Tax Court for the redetermination of his liability in respect of the tax (including interest, additional amounts, and additions to the tax provided by law) imposed upon the taxpayer. Upon such application, the Tax Court may require by subpoena, ordered by the Tax Court or any division thereof and signed by a judge, the production of all such books, papers, documents, correspondence, and other evidence within the United States the production of which, in the opinion of the Tax Court or division thereof, is necessary to enable the transferee to ascertain the liability of the taxpayer or preceding transferee and will not result in undue hardship to the taxpayer or preceding transferee. Such examination shall be had at such time and place as may be designated in the subpoena."]
  -- US:6903
  | .actingFiduciary =>
    ["Upon notice to the Secretary that any person is acting for another person in a fiduciary capacity, such fiduciary shall assume the powers, rights, duties, and privileges of such other person in respect of a tax imposed by this title (except as otherwise specifically provided and except that the tax shall be collected from the estate of such other person), until notice is given that the fiduciary capacity has terminated.",
    "Notice under this section shall be given in accordance with regulations prescribed by the Secretary."]
  -- US:6905
  | .executorLiability =>
    ["In the case of liability of a decedent for taxes imposed by subtitle A or by chapter 12, if the executor makes written application (filed after the return with respect to such taxes is made and filed in such manner and such form as may be prescribed by regulations of the Secretary) for release from personal liability for such taxes, the Secretary may notify the executor of the amount of such taxes. The executor, upon payment of the amount of which he is notified, or 9 months after receipt of the application if no notification is made by the Secretary before such date, shall be discharged from personal liability for any deficiency in such tax thereafter found to be due, and shall be entitled to a receipt or writing showing such discharge.",
    "For purposes of this section, the term “executor” means the executor or administrator of the decedent appointed, qualified, and acting within the United States.",
    "For discharge of executor from personal liability for taxes imposed under chapter 11, see section 2204."]
  -- US:7121
  | .closingFederal =>
    ["The Secretary is authorized to enter into an agreement in writing with any person relating to the liability of such person (or of the person or estate for whom he acts) in respect of any internal revenue tax for any taxable period.",
    "If such agreement is approved by the Secretary (within such time as may be stated in such agreement, or later agreed to) such agreement shall be final and conclusive, and, except upon a showing of fraud or malfeasance, or misrepresentation of a material fact—",
    "the case shall not be reopened as to the matters agreed upon or the agreement modified by any officer, employee, or agent of the United States, and",
    "in any suit, action, or proceeding, such agreement, or any determination, assessment, collection, payment, abatement, refund, or credit made in accordance therewith, shall not be annulled, modified, set aside, or disregarded."]
  -- US:7122
  | .compromiseFederal =>
    ["The Secretary may compromise any civil or criminal case arising under the internal revenue laws prior to reference to the Department of Justice for prosecution or defense; and the Attorney General or his delegate may compromise any such case after reference to the Department of Justice for prosecution or defense.",
    "Whenever a compromise is made by the Secretary in any case, there shall be placed on file in the office of the Secretary the opinion of the General Counsel for the Department of the Treasury or his delegate, with his reasons therefor, with a statement of—",
    "The amount of tax assessed,",
    "The amount of interest, additional amount, addition to the tax, or assessable penalty, imposed by law on the person against whom the tax is assessed, and",
    "The amount actually paid in accordance with the terms of the compromise.",
    "Notwithstanding the foregoing provisions of this subsection, no such opinion shall be required with respect to the compromise of any civil case in which the unpaid amount of tax assessed (including any interest, additional amount, addition to the tax, or assessable penalty) is less than $50,000. However, such compromise shall be subject to continuing quality review by the Secretary.",
    "The submission of any lump-sum offer-in-compromise shall be accompanied by the payment of 20 percent of the amount of such offer.",
    "For purposes of this section, the term “lump-sum offer-in-compromise” means any offer of payments made in 5 or fewer installments.",
    "The submission of any periodic payment offer-in-compromise shall be accompanied by the payment of the amount of the first proposed installment.",
    "Any failure to make an installment (other than the first installment) due under such offer-in-compromise during the period such offer is being evaluated by the Secretary may be treated by the Secretary as a withdrawal of such offer-in-compromise.",
    "The application of any payment made under this subsection to the assessed tax or other amounts imposed under this title with respect to such tax may be specified by the taxpayer.",
    "In the case of any assessed tax or other amounts imposed under this title with respect to such tax which is the subject of an offer-in-compromise to which this subsection applies, such tax or other amounts shall be reduced by any user fee imposed under this title with respect to such offer-in-compromise.",
    "The Secretary may issue regulations waiving any payment required under paragraph (1) in a manner consistent with the practices established in accordance with the requirements under subsection (d)(3).",
    "Paragraph (1), and any user fee otherwise required in connection with the submission of an offer-in-compromise, shall not apply to any offer-in-compromise with respect to a taxpayer who is an individual with adjusted gross income, as determined for the most recent taxable year for which such information is available, which does not exceed 250 percent of the applicable poverty level (as determined by the Secretary).",
    "The Secretary shall prescribe guidelines for officers and employees of the Internal Revenue Service to determine whether an offer-in-compromise is adequate and should be accepted to resolve a dispute.",
    "In prescribing guidelines under paragraph (1), the Secretary shall develop and publish schedules of national and local allowances designed to provide that taxpayers entering into a compromise have an adequate means to provide for basic living expenses.",
    "The guidelines shall provide that officers and employees of the Internal Revenue Service shall determine, on the basis of the facts and circumstances of each taxpayer, whether the use of the schedules published under subparagraph (A) is appropriate and shall not use the schedules to the extent such use would result in the taxpayer not having adequate means to provide for basic living expenses.",
    "The guidelines under paragraph (1) shall provide that—",
    "an officer or employee of the Internal Revenue Service shall not reject an offer-in-compromise from a low-income taxpayer solely on the basis of the amount of the offer,",
    "in the case of an offer-in-compromise which relates only to issues of liability of the taxpayer—",
    "such offer shall not be rejected solely because the Secretary is unable to locate the taxpayer’s return or return information for verification of such liability; and",
    "the taxpayer shall not be required to provide a financial statement, and",
    "any offer-in-compromise which does not meet the requirements of subparagraph (A)(i) or (B)(i), as the case may be, of subsection (c)(1) may be returned to the taxpayer as unprocessable.",
    "The Secretary shall establish procedures—",
    "for an independent administrative review of any rejection of a proposed offer-in-compromise or installment agreement made by a taxpayer under this section or section 6159 before such rejection is communicated to the taxpayer; and",
    "which allow a taxpayer to appeal any rejection of such offer or agreement to the Internal Revenue Service Independent Office of Appeals.",
    "Any offer-in-compromise submitted under this section shall be deemed to be accepted by the Secretary if such offer is not rejected by the Secretary before the date which is 24 months after the date of the submission of such offer. For purposes of the preceding sentence, any period during which any tax liability which is the subject of such offer-in-compromise is in dispute in any judicial proceeding shall not be taken into account in determining the expiration of the 24-month period.",
    "Notwithstanding any other provision of this section, if the Secretary determines that any portion of an application for an offer-in-compromise or installment agreement submitted under this section or section 6159 meets the requirement of clause (i) or (ii) of section 6702(b)(2)(A), then the Secretary may treat such portion as if it were never submitted and such portion shall not be subject to any further administrative or judicial review."]
  -- US:7123
  | .appealsProcess =>
    ["The Secretary shall prescribe procedures by which any taxpayer may request early referral of 1 or more unresolved issues from the examination or collection division to the Internal Revenue Service Independent Office of Appeals.",
    "The Secretary shall prescribe procedures under which a taxpayer or the Internal Revenue Service Independent Office of Appeals may request non-binding mediation on any issue unresolved at the conclusion of—",
    "appeals procedures; or",
    "unsuccessful attempts to enter into a closing agreement under section 7121 or a compromise under section 7122.",
    "The Secretary shall establish a pilot program under which a taxpayer and the Internal Revenue Service Independent Office of Appeals may jointly request binding arbitration on any issue unresolved at the conclusion of—",
    "appeals procedures; or",
    "unsuccessful attempts to enter into a closing agreement under section 7121 or a compromise under section 7122.",
    "The Secretary shall prescribe procedures under which an organization which claims to be described in section 501(c) may request an administrative appeal (including a conference relating to such appeal if requested by the organization) to the Internal Revenue Service Independent Office of Appeals of an adverse determination described in paragraph (2).",
    "For purposes of paragraph (1), an adverse determination is described in this paragraph if such determination is adverse to an organization with respect to—",
    "the initial qualification or continuing qualification of the organization as exempt from tax under section 501(a) or as an organization described in section 170(c)(2),",
    "the initial classification or continuing classification of the organization as a private foundation under section 509(a), or",
    "the initial classification or continuing classification of the organization as a private operating foundation under section 4942(j)(3)."]
  -- US:7205
  | .revenueOffense7205 =>
    ["Any individual required to supply information to his employer under section 3402 who willfully supplies false or fraudulent information, or who willfully fails to supply information thereunder which would require an increase in the tax to be withheld under section 3402, shall, in addition to any other penalty provided by law, upon conviction thereof, be fined not more than $1,000, or imprisoned not more than 1 year, or both.",
    "If any individual willfully makes a false certification under paragraph (1) or (2)(C) of section 3406(d), then such individual shall, in addition to any other penalty provided by law, upon conviction thereof, be fined not more than $1,000, or imprisoned not more than 1 year, or both."]
  -- US:7206
  | .revenueOffense7206 =>
    ["Any person who—",
    "Willfully makes and subscribes any return, statement, or other document, which contains or is verified by a written declaration that it is made under the penalties of perjury, and which he does not believe to be true and correct as to every material matter; or",
    "Willfully aids or assists in, or procures, counsels, or advises the preparation or presentation under, or in connection with any matter arising under, the internal revenue laws, of a return, affidavit, claim, or other document, which is fraudulent or is false as to any material matter, whether or not such falsity or fraud is with the knowledge or consent of the person authorized or required to present such return, affidavit, claim, or document; or",
    "Simulates or falsely or fraudulently executes or signs any bond, permit, entry, or other document required by the provisions of the internal revenue laws, or by any regulation made in pursuance thereof, or procures the same to be falsely or fraudulently executed, or advises, aids in, or connives at such execution thereof; or",
    "Removes, deposits, or conceals, or is concerned in removing, depositing, or concealing, any goods or commodities for or in respect whereof any tax is or shall be imposed, or any property upon which levy is authorized by section 6331, with intent to evade or defeat the assessment or collection of any tax imposed by this title; or",
    "In connection with any compromise under section 7122, or offer of such compromise, or in connection with any closing agreement under section 7121, or offer to enter into any such agreement, willfully—",
    "Conceals from any officer or employee of the United States any property belonging to the estate of a taxpayer or other person liable in respect of the tax, or",
    "Receives, withholds, destroys, mutilates, or falsifies any book, document, or record, or makes any false statement, relating to the estate or financial condition of the taxpayer or other person liable in respect of the tax;",
    "shall be guilty of a felony and, upon conviction thereof, shall be fined not more than $100,000 ($500,000 in the case of a corporation), or imprisoned not more than 3 years, or both, together with the costs of prosecution."]
  -- US:7208
  | .revenueOffense7208 =>
    ["Any person who—",
    "With intent to defraud, alters, forges, makes, or counterfeits any stamp, coupon, ticket, book, or other device prescribed under authority of this title for the collection or payment of any tax imposed by this title, or sells, lends, or has in his possession any such altered, forged, or counterfeited stamp, coupon, ticket, book, or other device, or makes, uses, sells, or has in his possession any material in imitation of the material used in the manufacture of such stamp, coupon, ticket, book, or other device; or",
    "Fraudulently cuts, tears, or removes from any vellum, parchment, paper, instrument, writing, package, or article, upon which any tax is imposed by this title, any adhesive stamp or the impression of any stamp, die, plate, or other article provided, made, or used in pursuance of this title; or",
    "Fraudulently uses, joins, fixes, or places to, with, or upon any vellum, parchment, paper, instrument, writing, package, or article, upon which any tax is imposed by this title,",
    "any adhesive stamp, or the impression of any stamp, die, plate, or other article, which has been cut, torn, or removed from any other vellum, parchment, paper, instrument, writing, package, or article, upon which any tax is imposed by this title; or",
    "any adhesive stamp or the impression of any stamp, die, plate, or other article of insufficient value; or",
    "any forged or counterfeited stamp, or the impression of any forged or counterfeited stamp, die, plate, or other article; or",
    "Willfully removes, or alters the cancellation or defacing marks of, or otherwise prepares, any adhesive stamp, with intent to use, or cause the same to be used, after it has already been used; or",
    "Knowingly or willfully buys, sells, offers for sale, or gives away, any such washed or restored stamp to any person for use, or knowingly uses the same; or",
    "Knowingly and without lawful excuse (the burden of proof of such excuse being on the accused) has in possession any washed, restored, altered stamp, which has been removed from any vellum, parchment, paper, instrument, writing, package, or article; or",
    "Commits the offense described in section 7271 (relating to disposal and receipt of stamped packages) with intent to defraud the revenue, or to defraud any person;",
    "shall be guilty of a felony and, upon conviction thereof, shall be fined not more than $10,000, or imprisoned not more than 5 years, or both."]
  -- US:7211
  | .revenueOffense7211 =>
    ["Whoever in connection with the sale or lease, or offer for sale or lease, of any article, or for the purpose of making such sale or lease, makes any statement, written or oral—",
    "intended or calculated to lead any person to believe that any part of the price at which such article is sold or leased, or offered for sale or lease, consists of a tax imposed under the authority of the United States, or",
    "ascribing a particular part of such price to a tax imposed under the authority of the United States,",
    "knowing that such statement is false or that the tax is not so great as the portion of such price ascribed to such tax, shall be guilty of a misdemeanor and, upon conviction thereof, shall be punished by a fine of not more than $1,000, or by imprisonment for not more than 1 year, or both."]
  -- US:7212
  | .revenueOffense7212 =>
    ["Whoever corruptly or by force or threats of force (including any threatening letter or communication) endeavors to intimidate or impede any officer or employee of the United States acting in an official capacity under this title, or in any other way corruptly or by force or threats of force (including any threatening letter or communication) obstructs or impedes, or endeavors to obstruct or impede, the due administration of this title, shall, upon conviction thereof, be fined not more than $5,000, or imprisoned not more than 3 years, or both, except that if the offense is committed only by threats of force, the person convicted thereof shall be fined not more than $3,000, or imprisoned not more than 1 year, or both. The term “threats of force”, as used in this subsection, means threats of bodily harm to the officer or employee of the United States or to a member of his family.",
    "Any person who forcibly rescues or causes to be rescued any property after it shall have been seized under this title, or shall attempt or endeavor so to do, shall, excepting in cases otherwise provided for, for every such offense, be fined not more than $500, or not more than double the value of the property so rescued, whichever is the greater, or be imprisoned not more than 2 years."]
  -- US:7213
  | .revenueOffense7213 =>
    ["It shall be unlawful for any officer or employee of the United States or any person described in section 6103(n) (or an officer or employee of any such person), or any former officer or employee, willfully to disclose to any person, except as authorized in this title, any return or return information (as defined in section 6103(b)). Any violation of this paragraph shall be a felony punishable upon conviction by a fine in any amount not exceeding $5,000, or imprisonment of not more than 5 years, or both, together with the costs of prosecution, and if such offense is committed by any officer or employee of the United States, he shall, in addition to any other punishment, be dismissed from office or discharged from employment upon conviction for such offense.",
    "It shall be unlawful for any person (not described in paragraph (1)) willfully to disclose to any person, except as authorized in this title, any return or return information (as defined in section 6103(b)) acquired by him or another person under subsection (d), (i)(1)(C), (3)(B)(i), or (7)(A)(ii), (k)(10), (13), (14), or (15), ( l )(6), (7), (8), (9), (10), (12), (15), (16), (19), (20), or (21) or (m)(2), (4), (5), (6), or (7) of section 6103 or under section 6104(c). Any violation of this paragraph shall be a felony punishable by a fine in any amount not exceeding $5,000, or imprisonment of not more than 5 years, or both, together with the costs of prosecution.",
    "It shall be unlawful for any person to whom any return or return information (as defined in section 6103(b)) is disclosed in a manner unauthorized by this title thereafter willfully to print or publish in any manner not provided by law any such return or return information. Any violation of this paragraph shall be a felony punishable by a fine in any amount not exceeding $5,000, or imprisonment of not more than 5 years, or both, together with the costs of prosecution.",
    "It shall be unlawful for any person willfully to offer any item of material value in exchange for any return or return information (as defined in section 6103(b)) and to receive as a result of such solicitation any such return or return information. Any violation of this paragraph shall be a felony punishable by a fine in any amount not exceeding $5,000, or imprisonment of not more than 5 years, or both, together with the costs of prosecution.",
    "It shall be unlawful for any person to whom a return or return information (as defined in section 6103(b)) is disclosed pursuant to the provisions of section 6103(e)(1)(D)(iii) willfully to disclose such return or return information in any manner not provided by law. Any violation of this paragraph shall be a felony punishable by a fine in any amount not to exceed $5,000, or imprisonment of not more than 5 years, or both, together with the costs of prosecution.",
    "Any officer or employee of the United States who divulges or makes known in any manner whatever not provided by law to any person the operations, style of work, or apparatus of any manufacturer or producer visited by him in the discharge of his official duties shall be guilty of a misdemeanor and, upon conviction thereof, shall be fined not more than $1,000, or imprisoned not more than 1 year, or both, together with the costs of prosecution; and the offender shall be dismissed from office or discharged from employment.",
    "All provisions of law relating to the disclosure of information, and all provisions of law relating to penalties for unauthorized disclosure of information, which are applicable in respect of any function under this title when performed by an officer or employee of the Treasury Department are likewise applicable in respect of such function when performed by any person who is a “delegate” within the meaning of section 7701(a)(12)(B).",
    "Any person who willfully divulges or makes known software (as defined in section 7612(d)(1)) to any person in violation of section 7612 shall be guilty of a felony and, upon conviction thereof, shall be fined not more than $5,000, or imprisoned not more than 5 years, or both, together with the costs of prosecution.",
    "For penalty for disclosure or use of information by preparers of returns, see section 7216.",
    "For penalties for disclosure of confidential information by any officer or employee of the United States or any department or agency thereof, see 18 U.S.C. 1905 ."]
  -- US:7214
  | .revenueOffense7214 =>
    ["Any officer or employee of the United States acting in connection with any revenue law of the United States—",
    "who is guilty of any extortion or willful oppression under color of law; or",
    "who knowingly demands other or greater sums than are authorized by law, or receives any fee, compensation, or reward, except as by law prescribed, for the performance of any duty; or",
    "who with intent to defeat the application of any provision of this title fails to perform any of the duties of his office or employment; or",
    "who conspires or colludes with any other person to defraud the United States; or",
    "who knowingly makes opportunity for any person to defraud the United States; or",
    "who does or omits to do any act with intent to enable any other person to defraud the United States; or",
    "who makes or signs any fraudulent entry in any book, or makes or signs any fraudulent certificate, return, or statement; or",
    "who, having knowledge or information of the violation of any revenue law by any person, or of fraud committed by any person against the United States under any revenue law, fails to report, in writing, such knowledge or information to the Secretary; or",
    "who demands, or accepts, or attempts to collect, directly or indirectly as payment or gift, or otherwise, any sum of money or other thing of value for the compromise, adjustment, or settlement of any charge or complaint for any violation or alleged violation of law, except as expressly authorized by law so to do;",
    "shall be dismissed from office or discharged from employment and, upon conviction thereof, shall be fined not more than $10,000, or imprisoned not more than 5 years, or both. The court may in its discretion award out of the fine so imposed an amount, not in excess of one-half thereof, for the use of the informer, if any, who shall be ascertained by the judgment of the court. The court also shall render judgment against the said officer or employee for the amount of damages sustained in favor of the party injured, to be collected by execution.",
    "Any internal revenue officer or employee interested, directly or indirectly, in the manufacture of tobacco, snuff, or cigarettes, or in the production, rectification, or redistillation of distilled spirits, shall be dismissed from office; and each such officer or employee so interested in any such manufacture or production, rectification, or redistillation or production of fermented liquors shall be fined not more than $5,000.",
    "For penalty on collecting or disbursing officers trading in public funds or debts or property, see 18 U.S.C. 1901 ."]
  -- US:7215
  | .revenueOffense7215 =>
    ["Any person who fails to comply with any provision of section 7512(b) shall, in addition to any other penalties provided by law, be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than $5,000, or imprisoned not more than one year, or both, together with the costs of prosecution.",
    "This section shall not apply—",
    "to any person, if such person shows that there was reasonable doubt as to (A) whether the law required collection of tax, or (B) who was required by law to collect tax, and",
    "to any person, if such person shows that the failure to comply with the provisions of section 7512(b) was due to circumstances beyond his control.",
    "For purposes of paragraph (2), a lack of funds existing immediately after the payment of wages (whether or not created by the payment of such wages) shall not be considered to be circumstances beyond the control of a person."]
  -- US:7216
  | .revenueOffense7216 =>
    ["Any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns of the tax imposed by chapter 1, or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly—",
    "discloses any information furnished to him for, or in connection with, the preparation of any such return, or",
    "uses any such information for any purpose other than to prepare, or assist in preparing, any such return,",
    "shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than $1,000 ($100,000 in the case of a disclosure or use to which section 6713(b) applies), or imprisoned not more than 1 year, or both, together with the costs of prosecution.",
    "Subsection (a) shall not apply to a disclosure of information if such disclosure is made—",
    "pursuant to any other provision of this title, or",
    "pursuant to an order of a court.",
    "Subsection (a) shall not apply to the use of information in the preparation of, or in connection with the preparation of, State and local tax returns and declarations of estimated tax of the person to whom the information relates.",
    "Subsection (a) shall not apply to a disclosure or use of information which is permitted by regulations prescribed by the Secretary under this section. Such regulations shall permit (subject to such conditions as such regulations shall provide) the disclosure or use of information for quality or peer reviews."]
  -- US:7217
  | .revenueOffense7217 =>
    ["It shall be unlawful for any applicable person to request, directly or indirectly, any officer or employee of the Internal Revenue Service to conduct or terminate an audit or other investigation of any particular taxpayer with respect to the tax liability of such taxpayer.",
    "Any officer or employee of the Internal Revenue Service receiving any request prohibited by subsection (a) shall report the receipt of such request to the Treasury Inspector General for Tax Administration.",
    "Subsection (a) shall not apply to any written request made—",
    "to an applicable person by or on behalf of the taxpayer and forwarded by such applicable person to the Internal Revenue Service;",
    "by an applicable person for disclosure of return or return information under section 6103 if such request is made in accordance with the requirements of such section; or",
    "by the Secretary of the Treasury as a consequence of the implementation of a change in tax policy.",
    "Any person who willfully violates subsection (a) or fails to report under subsection (b) shall be punished upon conviction by a fine in any amount not exceeding $5,000, or imprisonment of not more than 5 years, or both, together with the costs of prosecution.",
    "For purposes of this section, the term “applicable person” means—",
    "the President, the Vice President, any employee of the executive office of the President, and any employee of the executive office of the Vice President; and",
    "any individual (other than the Attorney General of the United States) serving in a position specified in section 5312 of title 5 , United States Code."]
  -- US:7271
  | .revenueOffense7271 =>
    ["Any person who with respect to any tax payable by stamps—",
    "Fails to comply with rules or regulations prescribed pursuant to section 6804 (relating to attachment, cancellation, etc., of stamps), unless such failure is shown to be due to reasonable cause and not willful neglect; or",
    "Makes, signs, issues, or accepts, or causes to be made, signed, issued, or accepted, any instrument, document, or paper of any kind or description whatsoever without the full amount of tax thereon being duly paid; or",
    "In the case of any container which is stamped, branded, or marked (whether or not under authority of law) in such manner as to show that the provisions of the internal revenue laws with respect to the contents or intended contents thereof have been complied with, and which is empty or contains any contents other than contents therein when the container was lawfully stamped, branded, or marked—",
    "Transfers or receives (whether by sale, gift, or otherwise) such container knowing it to be empty or to contain such other contents; or",
    "Stamps, brands, or marks such container, or otherwise produces such a stamped, branded, or marked container, knowing it to be empty or to contain such other contents;",
    "shall be liable for each such offense to a penalty of $50."]
  -- US:7272
  | .revenueOffense7272 =>
    ["Any person (other than persons required to register under subtitle E, or persons engaging in a trade or business on which a special tax is imposed by such subtitle) who fails to register with the Secretary as required by this title or by regulations issued thereunder shall be liable to a penalty of $50 ($10,000 in the case of a failure to register or reregister under section 4101).",
    "For provisions relating to persons required by this title to register, see sections 4101, 4412, and 7011."]
  -- US:7275
  | .revenueOffense7275 =>
    ["In the case of transportation by air all of which is taxable transportation (as defined in section 4262), the ticket for such transportation shall show the total of—",
    "the amount paid for such transportation, and",
    "the taxes imposed by subsections (a) and (b) of section 4261.",
    "In the case of transportation by air all of which is taxable transportation (as defined in section 4262) or would be taxable transportation if section 4262 did not include subsection (b) thereof, any advertising made by or on behalf of any person furnishing such transportation (or offering to arrange such transportation) which states the cost of such transportation shall—",
    "state such cost as the total of (A) the amount to be paid for such transportation, and (B) the taxes imposed by sections 4261(a), (b), and (c), and",
    "if any such advertising states separately the amount to be paid for such transportation or the amount of such taxes, state such total at least as prominently as the more prominently stated of the amount to be paid for such transportation or the amount of such taxes and shall describe such taxes substantially as: “user taxes to pay for airport construction and airway safety and operations”.",
    "In the case of transportation by air for which disclosure on the ticket or advertising for such transportation of the amounts paid for passenger taxes is required by subsection (a)(2) or (b)(1)(B), if such amounts are separately disclosed, it shall be unlawful for the disclosure of such amounts to include any amounts not attributable to such taxes.",
    "Nothing in this subsection shall prohibit the inclusion of amounts not attributable to the taxes imposed by subsection (a), (b), or (c) of section 4261 in the disclosure of the amount paid for transportation as required by subsection (a)(1) or (b)(1)(A), or in a separate disclosure of amounts not attributable to such taxes.",
    "Any person who violates any provision of subsection (a), (b), or (c) is, for each violation, guilty of a misdemeanor, and upon conviction thereof shall be fined not more than $100."]
  -- US:7213A
  | .revenueOffense7213A =>
    ["It shall be unlawful for—",
    "any officer or employee of the United States, or",
    "any person described in subsection ( l )(18) or (n) of section 6103 or an officer or employee of any such person,",
    "willfully to inspect, except as authorized in this title, any return or return information.",
    "It shall be unlawful for any person (not described in paragraph (1)) willfully to inspect, except as authorized in this title, any return or return information acquired by such person or another person under a provision of section 6103 referred to in section 7213(a)(2) or under section 6104(c).",
    "Any violation of subsection (a) shall be punishable upon conviction by a fine in any amount not exceeding $1,000, or imprisonment of not more than 1 year, or both, together with the costs of prosecution.",
    "An officer or employee of the United States who is convicted of any violation of subsection (a) shall, in addition to any other punishment, be dismissed from office or discharged from employment.",
    "For purposes of this section, the terms “inspect”, “return”, and “return information” have the respective meanings given such terms by section 6103(b)."]
  -- US:7301
  | .relatedProperty =>
    ["Any property on which, or for or in respect whereof, any tax is imposed by this title which shall be found in the possession or custody or within the control of any person, for the purpose of being sold or removed by him in fraud of the internal revenue laws, or with design to avoid payment of such tax, or which is removed, deposited, or concealed, with intent to defraud the United States of such tax or any part thereof, may be seized, and shall be forfeited to the United States.",
    "All property found in the possession of any person intending to manufacture the same into property of a kind subject to tax for the purpose of selling such taxable property in fraud of the internal revenue laws, or with design to evade the payment of such tax, may also be seized, and shall be forfeited to the United States.",
    "All property whatsoever, in the place or building, or any yard or enclosure, where the property described in subsection (a) or (b) is found, or which is intended to be used in the making of property described in subsection (a), with intent to defraud the United States of tax or any part thereof, on the property described in subsection (a) may also be seized, and shall be forfeited to the United States.",
    "All property used as a container for, or which shall have contained, property described in subsection (a) or (b) may also be seized, and shall be forfeited to the United States.",
    "Any property (including aircraft, vehicles, vessels, or draft animals) used to transport or for the deposit or concealment of property described in subsection (a) or (b), or any property used to transport or for the deposit or concealment of property which is intended to be used in the making or packaging of property described in subsection (a), may also be seized, and shall be forfeited to the United States."]
  -- US:7303
  | .fraudulentProperty =>
    ["There may be seized and forfeited to the United States the following:",
    "Every stamp involved in the offense described in section 7208 (relating to counterfeit, reused, cancelled, etc., stamps), and the vellum, parchment, document, paper, package, or article upon which such stamp was placed or impressed in connection with such offense.",
    "Any container involved in the offense described in section 7271 (relating to disposal of stamped packages), and of the contents of such container.",
    "All property to which any false or fraudulent instrument involved in the offense described in section 7207 relates."]
  -- US:7323
  | .forfeitureAction =>
    ["The proceedings to enforce such forfeitures shall be in the nature of a proceeding in rem in the United States District Court for the district where such seizure is made.",
    "In case bond as provided in section 7324(3) shall have been executed and the property returned before seizure thereof by virtue of process in the proceedings in rem authorized in subsection (a) of this section, the marshal shall give notice of pendency of proceedings in court to the parties executing said bond, by personal service or publication, and in such manner and form as the court may direct, and the court shall thereupon have jurisdiction of said matter and parties in the same manner as if such property had been seized by virtue of the process aforesaid.",
    "The cost of seizure made before process issues shall be taxable by the court."]
  -- US:7324
  | .perishableSale =>
    ["When any property which is seized under the provisions of section 7301 or section 7302 is liable to perish or become greatly reduced in price or value by keeping, or when it cannot be kept without great expense—",
    "The owner thereof, or the United States marshal of the district, may apply to the Secretary to examine it; and",
    "If, in the opinion of the Secretary, it shall be necessary that such property should be sold to prevent such waste or expense, the Secretary shall appraise the same; and thereupon",
    "The owner shall have such property returned to him upon giving bond in an amount equal to such appraised value to abide the final order, decree, or judgment of the court having cognizance of the case, and to pay the amount of said appraised value to the Secretary, the United States marshal, or otherwise, as may be ordered and directed by the court, which bond shall be filed by the Secretary with the United States attorney for the district in which the proceedings in rem authorized in section 7323 may be commenced.",
    "If such owner shall neglect or refuse to give such bond, the Secretary shall issue to any Treasury officer or employee or to the United States marshal an order to sell the same.",
    "Such Treasury officer or employee or the marshal shall as soon as practicable make public sale of such property in accordance with such regulations as may be prescribed by the Secretary.",
    "The proceeds of the sale, after deducting the reasonable costs of the seizure and sale, shall be paid to the court to abide its final order, decree, or judgment.",
    "For provisions relating to form and sureties on bonds, see section 7101."]
  -- US:7325
  | .smallForfeiture =>
    ["In all cases of seizure of any goods, wares, or merchandise as being subject to forfeiture under any provision of this title which, in the opinion of the Secretary, are of the appraised value of $100,000 or less, the Secretary shall, except in cases otherwise provided, proceed as follows:",
    "The Secretary shall cause a list containing a particular description of the goods, wares, or merchandise seized to be prepared in duplicate, and an appraisement thereof to be made by three sworn appraisers, to be selected by the Secretary who shall be respectable and disinterested citizens of the United States residing within the internal revenue district wherein the seizure was made. Such list and appraisement shall be properly attested by the Secretary and such appraisers. Each appraiser shall be allowed for his services such compensation as the Secretary shall by regulations prescribe, to be paid in the manner similar to that provided for other necessary charges incurred in collecting internal revenue.",
    "If such goods are found by such appraisers to be of the value of $100,000 or less, the Secretary shall publish a notice for 3 weeks, in some newspaper of the district where the seizure was made, describing the articles and stating the time, place, and cause of their seizure, and requiring any person claiming them to appear and make such claim within 30 days from the date of the first publication of such notice.",
    "Any person claiming the goods, wares, or merchandise so seized, within the time specified in the notice, may file with the Secretary a claim, stating his interest in the articles seized, and may execute a bond to the United States in the penal sum of $2,500, conditioned that, in case of condemnation of the articles so seized, the obligors shall pay all the costs and expenses of the proceedings to obtain such condemnation; and upon the delivery of such bond to the Secretary, he shall transmit the same, with the duplicate list or description of the goods seized, to the United States attorney for the district, and such attorney shall proceed thereon in the ordinary manner prescribed by law.",
    "If no claim is interposed and no bond is given within the time above specified, the Secretary shall give reasonable notice of the sale of the goods, wares, or merchandise by publication, and, at the time and place specified in the notice, shall, unless otherwise provided by law, sell the articles so seized at public auction, or upon competitive bids, in accordance with such regulations as may be prescribed by the Secretary."]
  -- US:7328
  | .forfeitureRoutes =>
    ["For the issuance of certificates of probable cause relieving officers making seizures of responsibility for damages, see 28 U. S. C. 2465.",
    "For provisions relating to forfeitures generally in connection with alcohol taxes, see chapter 51.",
    "For provisions relating to forfeitures generally in connection with tobacco taxes, see chapter 52.",
    "For provisions relating to forfeitures generally in connection with taxes on certain firearms, see chapter 53."]
  -- US:7341
  | .fraudSale =>
    ["Whenever any person who is liable to pay any tax imposed by this title upon, for, or in respect of, any property sells or causes or allows the same to be sold before such tax is paid, with intent to avoid such tax, or in fraud of the internal revenue laws, any debt contracted in such sale, and any security given therefor, unless the same shall have been bona fide transferred to an innocent holder, shall be void, and the collection thereof shall not be enforced in any court.",
    "If such property has been paid for, in whole or in part, the sum so paid shall be deemed forfeited.",
    "Any person who shall sue for the sum so paid (in an action of debt) shall recover from the seller the amount so paid, one-half to his own use and the other half to the use of the United States."]
  -- US:7345
  | .passportAction =>
    ["If the Secretary receives certification by the Commissioner of Internal Revenue that an individual has a seriously delinquent tax debt, the Secretary shall transmit such certification to the Secretary of State for action with respect to denial, revocation, or limitation of a passport pursuant to section 32101 of the FAST Act.",
    "For purposes of this section, the term “seriously delinquent tax debt” means an unpaid, legally enforceable Federal tax liability of an individual—",
    "which has been assessed,",
    "which is greater than $50,000, and",
    "with respect to which—",
    "a notice of lien has been filed pursuant to section 6323 and the administrative rights under section 6320 with respect to such filing have been exhausted or have lapsed, or",
    "a levy is made pursuant to section 6331.",
    "Such term shall not include—",
    "a debt that is being paid in a timely manner pursuant to an agreement to which the individual is party under section 6159 or 7122, and",
    "a debt with respect to which collection is suspended with respect to the individual—",
    "because a due process hearing under section 6330 is requested or pending, or",
    "because an election under subsection (b) or (c) of section 6015 is made or relief under subsection (f) of such section is requested.",
    "In the case of an individual with respect to whom the Commissioner makes a certification under subsection (a), the Commissioner shall notify the Secretary (and the Secretary shall subsequently notify the Secretary of State) if such certification is found to be erroneous or if the debt with respect to such certification is fully satisfied or ceases to be a seriously delinquent tax debt by reason of subsection (b)(2).",
    "In the case of a debt that has been fully satisfied or has become legally unenforceable, such notification shall be made not later than the date required for issuing the certificate of release of lien with respect to such debt under section 6325(a).",
    "In the case of an individual who makes an election under subsection (b) or (c) of section 6015, or requests relief under subsection (f) of such section, such notification shall be made not later than 30 days after any such election or request.",
    "In the case of an installment agreement under section 6159 or an offer-in-compromise under section 7122, such notification shall be made not later than 30 days after such agreement is entered into or such offer is accepted by the Secretary.",
    "In the case of a certification found to be erroneous, such notification shall be made as soon as practicable after such finding.",
    "The Commissioner shall contemporaneously notify an individual of any certification under subsection (a), or any reversal of certification under subsection (c), with respect to such individual. Such notice shall include a description in simple and nontechnical terms of the right to bring a civil action under subsection (e).",
    "After the Commissioner notifies an individual under subsection (d), the taxpayer may bring a civil action against the United States in a district court of the United States, or against the Commissioner in the Tax Court, to determine whether the certification was erroneous or whether the Commissioner has failed to reverse the certification. For purposes of the preceding sentence, the court first acquiring jurisdiction over such an action shall have sole jurisdiction.",
    "If the court determines that such certification was erroneous, then the court may order the Secretary to notify the Secretary of State that such certification was erroneous.",
    "In the case of a calendar year beginning after 2016, the dollar amount in subsection (b)(1)(B) shall be increased by an amount equal to—",
    "such dollar amount, multiplied by",
    "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year, determined by substituting “calendar year 2015” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
    "If any amount as adjusted under the preceding sentence is not a multiple of $1,000, such amount shall be rounded to the nearest multiple of $1,000.",
    "A certification under subsection (a) or reversal of certification under subsection (c) may only be delegated by the Commissioner of Internal Revenue to the Deputy Commissioner for Services and Enforcement, or the Commissioner of an operating division, of the Internal Revenue Service."]
  -- US:7402
  | .districtMatter =>
    ["The district courts of the United States at the instance of the United States shall have such jurisdiction to make and issue in civil actions, writs and orders of injunction, and of ne exeat republica , orders appointing receivers, and such other orders and processes, and to render such judgments and decrees as may be necessary or appropriate for the enforcement of the internal revenue laws. The remedies hereby provided are in addition to and not exclusive of any and all other remedies of the United States in such courts or otherwise to enforce such laws.",
    "If any person is summoned under the internal revenue laws to appear, to testify, or to produce books, papers, or other data, the district court of the United States for the district in which such person resides or may be found shall have jurisdiction by appropriate process to compel such attendance, testimony, or production of books, papers, or other data.",
    "Any officer or employee of the United States acting under authority of this title, or any person acting under or by authority of any such officer or employee, receiving any injury to his person or property in the discharge of his duty shall be entitled to maintain an action for damages therefor, in the district court of the United States, in the district wherein the party doing the injury may reside or shall be found.",
    "",
    "The United States district courts shall have jurisdiction of any action brought by the United States to quiet title to property if the title claimed by the United States to such property was derived from enforcement of a lien under this title.",
    "For general jurisdiction of the district courts of the United States in civil actions involving internal revenue, see section 1340 of title 28 of the United States Code."]
  -- US:7403
  | .districtLien =>
    ["In any case where there has been a refusal or neglect to pay any tax, or to discharge any liability in respect thereof, whether or not levy has been made, the Attorney General or his delegate, at the request of the Secretary, may direct a civil action to be filed in a district court of the United States to enforce the lien of the United States under this title with respect to such tax or liability or to subject any property, of whatever nature, of the delinquent, or in which he has any right, title, or interest, to the payment of such tax or liability. For purposes of the preceding sentence, any acceleration of payment under section 6166(g) shall be treated as a neglect to pay tax.",
    "All persons having liens upon or claiming any interest in the property involved in such action shall be made parties thereto.",
    "The court shall, after the parties have been duly notified of the action, proceed to adjudicate all matters involved therein and finally determine the merits of all claims to and liens upon the property, and, in all cases where a claim or interest of the United States therein is established, may decree a sale of such property, by the proper officer of the court, and a distribution of the proceeds of such sale according to the findings of the court in respect to the interests of the parties and of the United States. If the property is sold to satisfy a first lien held by the United States, the United States may bid at the sale such sum, not exceeding the amount of such lien with expenses of sale, as the Secretary directs.",
    "In any such proceeding, at the instance of the United States, the court may appoint a receiver to enforce the lien, or, upon certification by the Secretary during the pendency of such proceedings that it is in the public interest, may appoint a receiver with all the powers of a receiver in equity."]
  -- US:7407
  | .preparerInjunction =>
    ["A civil action in the name of the United States to enjoin any person who is a tax return preparer from further engaging in any conduct described in subsection (b) or from further acting as a tax return preparer may be commenced at the request of the Secretary. Any action under this section shall be brought in the District Court of the United States for the district in which the tax return preparer resides or has his principal place of business or in which the taxpayer with respect to whose tax return the action is brought resides. The court may exercise its jurisdiction over such action (as provided in section 7402(a)) separate and apart from any other action brought by the United States against such tax return preparer or any taxpayer.",
    "In any action under subsection (a), if the court finds—",
    "that a tax return preparer has—",
    "engaged in any conduct subject to penalty under section 6694 or 6695, or subject to any criminal penalty provided by this title,",
    "misrepresented his eligibility to practice before the Internal Revenue Service, or otherwise misrepresented his experience or education as a tax return preparer,",
    "guaranteed the payment of any tax refund or the allowance of any tax credit, or",
    "engaged in any other fraudulent or deceptive conduct which substantially interferes with the proper administration of the Internal Revenue laws, and",
    "that injunctive relief is appropriate to prevent the recurrence of such conduct,",
    "the court may enjoin such person from further engaging in such conduct. If the court finds that a tax return preparer has continually or repeatedly engaged in any conduct described in subparagraphs (A) through (D) of this subsection and that an injunction prohibiting such conduct would not be sufficient to prevent such person’s interference with the proper administration of this title, the court may enjoin such person from acting as a tax return preparer."]
  -- US:7408
  | .promoterInjunction =>
    ["A civil action in the name of the United States to enjoin any person from further engaging in specified conduct may be commenced at the request of the Secretary. Any action under this section shall be brought in the district court of the United States for the district in which such person resides, has his principal place of business, or has engaged in specified conduct. The court may exercise its jurisdiction over such action (as provided in section 7402(a)) separate and apart from any other action brought by the United States against such person.",
    "In any action under subsection (a), if the court finds—",
    "that the person has engaged in any specified conduct, and",
    "that injunctive relief is appropriate to prevent recurrence of such conduct,",
    "the court may enjoin such person from engaging in such conduct or in any other activity subject to penalty under this title.",
    "For purposes of this section, the term “specified conduct” means any action, or failure to take action, which is—",
    "subject to penalty under section 6700, 6701, 6707, or 6708, or",
    "in violation of any requirement under regulations issued under section 330 of title 31 , United States Code.",
    "If any citizen or resident of the United States does not reside in, and does not have his principal place of business in, any United States judicial district, such citizen or resident shall be treated for purposes of this section as residing in the District of Columbia."]
  -- US:7409
  | .politicalInjunction =>
    ["If the requirements of paragraph (2) are met, a civil action in the name of the United States may be commenced at the request of the Secretary to enjoin any section 501(c)(3) organization from further making political expenditures and for such other relief as may be appropriate to ensure that the assets of such organization are preserved for charitable or other purposes specified in section 501(c)(3). Any action under this section shall be brought in the district court of the United States for the district in which such organization has its principal place of business or for any district in which it has made political expenditures. The court may exercise its jurisdiction over such action (as provided in section 7402(a)) separate and apart from any other action brought by the United States against such organization.",
    "An action may be brought under subsection (a) only if—",
    "the Internal Revenue Service has notified the organization of its intention to seek an injunction under this section if the making of political expenditures does not immediately cease, and",
    "the Commissioner of Internal Revenue has personally determined that—",
    "such organization has flagrantly participated in, or intervened in (including the publication or distribution of statements), any political campaign on behalf of (or in opposition to) any candidate for public office, and",
    "injunctive relief is appropriate to prevent future political expenditures.",
    "In any action under subsection (a), if the court finds on the basis of clear and convincing evidence that—",
    "such organization has flagrantly participated in, or intervened in (including the publication or distribution of statements), any political campaign on behalf of (or in opposition to) any candidate for public office, and",
    "injunctive relief is appropriate to prevent future political expenditures,",
    "the court may enjoin such organization from making political expenditures and may grant such other relief as may be appropriate to ensure that the assets of such organization are preserved for charitable or other purposes specified in section 501(c)(3).",
    "For purposes of this section, the terms “section 501(c)(3) organization” and “political expenditures” have the respective meanings given to such terms by section 4955."]
  -- US:7410
  | .enforcementVenue =>
    ["For provisions for collecting taxes in general, see chapter 64.",
    "For venue in a civil action for the collection of any tax, see section 1396 of Title 28 of the United States Code.",
    "For venue of a proceeding for the recovery of any fine, penalty, or forfeiture, see section 1395 of Title 28 of the United States Code."]
  -- US:7421
  | .restraintBar =>
    ["Except as provided in sections 6015(e), 6212(a) and (c), 6213(a), 6232(c), 6330(e)(1), 6331(i), 6672(c), 6694(c), 7426(a) and (b)(1), 7429(b), and 7436, no suit for the purpose of restraining the assessment or collection of any tax shall be maintained in any court by any person, whether or not such person is the person against whom such tax was assessed.",
    "No suit shall be maintained in any court for the purpose of restraining the assessment or collection (pursuant to the provisions of chapter 71) of—",
    "the amount of the liability, at law or in equity, of a transferee of property of a taxpayer in respect of any internal revenue tax, or",
    "the amount of the liability of a fiduciary under section 3713(b) of title 31 , United States Code, in respect of any such tax."]
  -- US:7423
  | .officialRefund =>
    ["The Secretary, subject to regulations prescribed by the Secretary, is authorized to repay—",
    "To any officer or employee of the United States the full amount of such sums of money as may be recovered against him in any court, for any internal revenue taxes collected by him, with the cost and expense of suit; also",
    "All damages and costs recovered against any officer or employee of the United States in any suit brought against him by reason of anything done in the due performance of his official duty under this title."]
  -- US:7429
  | .immediateJudicialReview =>
    ["No assessment may be made under section 6851(a), 6852(a), 6861(a), or 6862, and no levy may be made under section 6331(a) less than 30 days after notice and demand for payment is made, unless the Chief Counsel for the Internal Revenue Service (or such Counsel’s delegate) personally approves (in writing) such assessment or levy.",
    "Within 5 days after the day on which such an assessment or levy is made, the Secretary shall provide the taxpayer with a written statement of the information upon which the Secretary relied in making such assessment or levy.",
    "Within 30 days after the day on which the taxpayer is furnished the written statement described in paragraph (1), or within 30 days after the last day of the period within which such statement is required to be furnished, the taxpayer may request the Secretary to review the action taken.",
    "After a request for review is made under paragraph (2), the Secretary shall determine—",
    "whether or not—",
    "the making of the assessment under section 6851, 6861, or 6862, as the case may be, is reasonable under the circumstances, and",
    "the amount so assessed or demanded as a result of the action taken under section 6851, 6861, or 6862 is appropriate under the circumstances, or",
    "whether or not the levy described in subsection (a)(1) is reasonable under the circumstances.",
    "Within 90 days after the earlier of—",
    "the day the Secretary notifies the taxpayer of the Secretary’s determination described in subsection (a)(3), or",
    "the 16th day after the request described in subsection (a)(2) was made,",
    "the taxpayer may bring a civil action against the United States for a determination under this subsection in the court with jurisdiction determined under paragraph (2).",
    "Except as provided in subparagraph (B), the district courts of the United States shall have exclusive jurisdiction over any civil action for a determination under this subsection.",
    "If a petition for a redetermination of a deficiency under section 6213(a) has been timely filed with the Tax Court before the making of an assessment or levy that is subject to the review procedures of this section, and 1 or more of the taxes and taxable periods before the Tax Court because of such petition is also included in the written statement that is provided to the taxpayer under subsection (a), then the Tax Court also shall have jurisdiction over any civil action for a determination under this subsection with respect to all the taxes and taxable periods included in such written statement.",
    "Within 20 days after a proceeding is commenced under paragraph (1), the court shall determine—",
    "whether or not—",
    "the making of the assessment under section 6851, 6861, or 6862, as the case may be, is reasonable under the circumstances, and",
    "the amount so assessed or demanded as a result of the action taken under section 6851, 6861, or 6862 is appropriate under the circumstances, or",
    "whether or not the levy described in subsection (a)(1) is reasonable under the circumstances.",
    "If the court determines that proper service was not made on the United States or on the Secretary, as may be appropriate, within 5 days after the date of the commencement of the proceeding, then the running of the 20-day period set forth in the preceding sentence shall not begin before the day on which proper service was made on the United States or on the Secretary, as may be appropriate.",
    "If the court determines that the making of such levy is unreasonable, that the making of such assessment is unreasonable, or that the amount assessed or demanded is inappropriate, then the court may order the Secretary to release such levy, to abate such assessment, to redetermine (in whole or in part) the amount assessed or demanded, or to take such other action as the court finds appropriate.",
    "If the taxpayer requests an extension of the 20-day period set forth in subsection (b)(2) and establishes reasonable grounds why such extension should be granted, the court may grant an extension of not more than 40 additional days.",
    "For purposes of this section, Saturday, Sunday, or a legal holiday in the District of Columbia shall not be counted as the last day of any period.",
    "A civil action in a district court under subsection (b) shall be commenced only in the judicial district described in section 1402(a)(1) or (2) of title 28, United States Code.",
    "If a civil action is filed under subsection (b) with the Tax Court and such court finds that there is want of jurisdiction because of the jurisdiction provisions of subsection (b)(2), then the Tax Court shall, if such court determines it is in the interest of justice, transfer the civil action to the district court in which the action could have been brought at the time such action was filed. Any civil action so transferred shall proceed as if such action had been filed in the district court to which such action is transferred on the date on which such action was actually filed in the Tax Court from which such action is transferred.",
    "Any determination made by a court under this section shall be final and conclusive and shall not be reviewed by any other court.",
    "In a proceeding under subsection (b) involving the issue of whether the making of a levy described in subsection (a)(1) or the making of an assessment under section 6851, 6852, 6861, or 6862 is reasonable under the circumstances, the burden of proof in respect to such issue shall be upon the Secretary.",
    "In a proceeding under subsection (b) involving the issue of whether an amount assessed or demanded as a result of action taken under section 6851, 6852, 6861, or 6862 is appropriate under the circumstances, the Secretary shall provide a written statement which contains any information with respect to which his determination of the amount assessed was based, but the burden of proof in respect of such issue shall be upon the taxpayer."]
  -- US:7437
  | .actionLinks =>
    ["For determination of amount of any tax, additions to tax, etc., in title 11 cases, see section 505 of title 11 of the United States Code.",
    "For exclusion of tax liability from discharge in cases under title 11 of the United States Code, see section 523 of such title 11.",
    "For recognition of tax liens in cases under title 11 of the United States Code, see sections 545 and 724 of such title 11.",
    "For collection of taxes in connection with plans for individuals with regular income in cases under title 11 of the United States Code, see section 1328 of such title 11.",
    "For provisions permitting the United States to be made party defendant in a proceeding in a State court for the foreclosure of a lien upon real estate where the United States may have claim upon the premises involved, see section 2410 of Title 28 of the United States Code.",
    "For priority of lien of the United States in case of insolvency, see section 3713(a) of title 31 , United States Code.",
    "For interest on judgments for overpayments, see section 2411(a) of Title 28 of the United States Code.",
    "For review of a Tax Court decision, see section 7482.",
    "For statute prohibiting suits to replevy property taken under revenue laws, see section 2463 of Title 28 of the United States Code."]
  -- US:7431
  | .damagesForDisclosure =>
    ["If any officer or employee of the United States knowingly, or by reason of negligence, inspects or discloses any return or return information with respect to a taxpayer in violation of any provision of section 6103, such taxpayer may bring a civil action for damages against the United States in a district court of the United States.",
    "If any person who is not an officer or employee of the United States knowingly, or by reason of negligence, inspects or discloses any return or return information with respect to a taxpayer in violation of any provision of section 6103 or in violation of section 6104(c), such taxpayer may bring a civil action for damages against such person in a district court of the United States.",
    "No liability shall arise under this section with respect to any inspection or disclosure—",
    "which results from a good faith, but erroneous, interpretation of section 6103, or",
    "which is requested by the taxpayer.",
    "In any action brought under subsection (a), upon a finding of liability on the part of the defendant, the defendant shall be liable to the plaintiff in an amount equal to the sum of—",
    "the greater of—",
    "$1,000 for each act of unauthorized inspection or disclosure of a return or return information with respect to which such defendant is found liable, or",
    "the sum of—",
    "the actual damages sustained by the plaintiff as a result of such unauthorized inspection or disclosure, plus",
    "in the case of a willful inspection or disclosure or an inspection or disclosure which is the result of gross negligence, punitive damages, plus",
    "the costs of the action, plus",
    "in the case of a plaintiff which is described in section 7430(c)(4)(A)(ii), reasonable attorneys fees, except that if the defendant is the United States, reasonable attorneys fees may be awarded only if the plaintiff is the prevailing party (as determined under section 7430(c)(4)).",
    "Notwithstanding any other provision of law, an action to enforce any liability created under this section may be brought, without regard to the amount in controversy, at any time within 2 years after the date of discovery by the plaintiff of the unauthorized inspection or disclosure.",
    "If any person is criminally charged by indictment or information with inspection or disclosure of a taxpayer’s return or return information in violation of—",
    "paragraph (1) or (2) of section 7213(a),",
    "section 7213A(a), or",
    "subparagraph (B) of section 1030(a)(2) of title 18 , United States Code,",
    "the Secretary shall notify such taxpayer as soon as practicable of such inspection or disclosure. The Secretary shall also notify such taxpayer if the Internal Revenue Service or a Federal or State agency (upon notice to the Secretary by such Federal or State agency) proposes an administrative determination as to disciplinary or adverse action against an employee arising from the employee’s unauthorized inspection or disclosure of the taxpayer’s return or return information. The notice described in this subsection shall include the date of the unauthorized inspection or disclosure and the rights of the taxpayer under such administrative determination.",
    "For purposes of this section, the terms “inspect”, “inspection”, “return”, and “return information” have the respective meanings given such terms by section 6103(b).",
    "For purposes of this section—",
    "any information obtained under section 3406 (including information with respect to any payee certification failure under subsection (d) thereof) shall be treated as return information, and",
    "any inspection or use of such information other than for purposes of meeting any requirement under section 3406 or (subject to the safeguards set forth in section 6103) for purposes permitted under section 6103 shall be treated as a violation of section 6103.",
    "For purposes of subsection (b), the reference to section 6103 shall be treated as including a reference to section 3406.",
    "For purposes of this section, any reference to section 6103 shall be treated as including a reference to section 6311(e)."]
  -- US:7432
  | .unreleasedLienDamages =>
    ["If any officer or employee of the Internal Revenue Service knowingly, or by reason of negligence, fails to release a lien under section 6325 on property of the taxpayer, such taxpayer may bring a civil action for damages against the United States in a district court of the United States.",
    "In any action brought under subsection (a), upon a finding of liability on the part of the defendant, the defendant shall be liable to the plaintiff in an amount equal to the sum of—",
    "actual, direct economic damages sustained by the plaintiff which, but for the actions of the defendant, would not have been sustained, plus",
    "the costs of the action.",
    "Claims pursuant to this section shall be payable out of funds appropriated under section 1304 of title 31 , United States Code.",
    "A judgment for damages shall not be awarded under subsection (b) unless the court determines that the plaintiff has exhausted the administrative remedies available to such plaintiff within the Internal Revenue Service.",
    "The amount of damages awarded under subsection (b)(1) shall be reduced by the amount of such damages which could have reasonably been mitigated by the plaintiff.",
    "Notwithstanding any other provision of law, an action to enforce liability created under this section may be brought without regard to the amount in controversy and may be brought only within 2 years after the date the right of action accrues.",
    "The Secretary shall by regulation prescribe reasonable procedures for a taxpayer to notify the Secretary of the failure to release a lien under section 6325 on property of the taxpayer."]
  -- US:7433
  | .damagesAgainstIRS =>
    ["If, in connection with any collection of Federal tax with respect to a taxpayer, any officer or employee of the Internal Revenue Service recklessly or intentionally, or by reason of negligence, disregards any provision of this title, or any regulation promulgated under this title, such taxpayer may bring a civil action for damages against the United States in a district court of the United States. Except as provided in section 7432, such civil action shall be the exclusive remedy for recovering damages resulting from such actions.",
    "In any action brought under subsection (a) or petition filed under subsection (e), upon a finding of liability on the part of the defendant, the defendant shall be liable to the plaintiff in an amount equal to the lesser of $1,000,000 ($100,000, in the case of negligence) or the sum of—",
    "actual, direct economic damages sustained by the plaintiff as a proximate result of the reckless or intentional or negligent actions of the officer or employee, and",
    "the costs of the action.",
    "Claims pursuant to this section shall be payable out of funds appropriated under section 1304 of title 31 , United States Code.",
    "A judgment for damages shall not be awarded under subsection (b) unless the court determines that the plaintiff has exhausted the administrative remedies available to such plaintiff within the Internal Revenue Service.",
    "The amount of damages awarded under subsection (b)(1) shall be reduced by the amount of such damages which could have reasonably been mitigated by the plaintiff.",
    "Notwithstanding any other provision of law, an action to enforce liability created under this section may be brought without regard to the amount in controversy and may be brought only within 2 years after the date the right of action accrues.",
    "If, in connection with any collection of Federal tax with respect to a taxpayer, any officer or employee of the Internal Revenue Service willfully violates any provision of section 362 (relating to automatic stay) or 524 (relating to effect of discharge) of title 11, United States Code (or any successor provision), or any regulation promulgated under such provision, such taxpayer may petition the bankruptcy court to recover damages against the United States.",
    "Except as provided in subparagraph (B), notwithstanding section 105 of such title 11, such petition shall be the exclusive remedy for recovering damages resulting from such actions.",
    "Subparagraph (A) shall not apply to an action under section 362(h) of such title 11 for a violation of a stay provided by section 362 of such title; except that—",
    "administrative and litigation costs in connection with such an action may only be awarded under section 7430; and",
    "administrative costs may be awarded only if incurred on or after the date that the bankruptcy petition is filed."]
  -- US:7434
  | .fraudInformationCase =>
    ["If any person willfully files a fraudulent information return with respect to payments purported to be made to any other person, such other person may bring a civil action for damages against the person so filing such return.",
    "In any action brought under subsection (a), upon a finding of liability on the part of the defendant, the defendant shall be liable to the plaintiff in an amount equal to the greater of $5,000 or the sum of—",
    "any actual damages sustained by the plaintiff as a proximate result of the filing of the fraudulent information return (including any costs attributable to resolving deficiencies asserted as a result of such filing),",
    "the costs of the action, and",
    "in the court’s discretion, reasonable attorneys’ fees.",
    "Notwithstanding any other provision of law, an action to enforce the liability created under this section may be brought without regard to the amount in controversy and may be brought only within the later of—",
    "6 years after the date of the filing of the fraudulent information return, or",
    "1 year after the date such fraudulent information return would have been discovered by exercise of reasonable care.",
    "Any person bringing an action under subsection (a) shall provide a copy of the complaint to the Internal Revenue Service upon the filing of such complaint with the court.",
    "The decision of the court awarding damages in an action brought under subsection (a) shall include a finding of the correct amount which should have been reported in the information return.",
    "For purposes of this section, the term “information return” means any statement described in section 6724(d)(1)(A)."]
  -- US:7435
  | .improperTrade =>
    ["If any officer or employee of the United States intentionally compromises the determination or collection of any tax due from an attorney, certified public accountant, or enrolled agent representing a taxpayer in exchange for information conveyed by the taxpayer to the attorney, certified public accountant, or enrolled agent for purposes of obtaining advice concerning the taxpayer’s tax liability, such taxpayer may bring a civil action for damages against the United States in a district court of the United States. Such civil action shall be the exclusive remedy for recovering damages resulting from such actions.",
    "In any action brought under subsection (a), upon a finding of liability on the part of the defendant, the defendant shall be liable to the plaintiff in an amount equal to the lesser of $500,000 or the sum of—",
    "actual, direct economic damages sustained by the plaintiff as a proximate result of the information disclosure, and",
    "the costs of the action.",
    "Damages shall not include the taxpayer’s liability for any civil or criminal penalties, or other losses attributable to incarceration or the imposition of other criminal sanctions.",
    "Claims pursuant to this section shall be payable out of funds appropriated under section 1304 of title 31 , United States Code.",
    "Notwithstanding any other provision of law, an action to enforce liability created under this section may be brought without regard to the amount in controversy and may be brought only within 2 years after the date the actions creating such liability would have been discovered by exercise of reasonable care.",
    "Upon a certification by the Commissioner or the Commissioner’s delegate that there is an ongoing investigation or prosecution of the taxpayer, the district court before which an action under this section is pending shall stay all proceedings with respect to such action pending the conclusion of the investigation or prosecution.",
    "Subsection (a) shall not apply to information conveyed to an attorney, certified public accountant, or enrolled agent for the purpose of perpetrating a fraud or crime."]
  -- US:7433A
  | .damagesAgainstContractor =>
    ["Subject to the modifications provided by subsection (b), section 7433 shall apply to the acts and omissions of any person performing services under a qualified tax collection contract (as defined in section 6306(b)) to the same extent and in the same manner as if such person were an employee of the Internal Revenue Service.",
    "For purposes of subsection (a):",
    "Any civil action brought under section 7433 by reason of this section shall be brought against the person who entered into the qualified tax collection contract with the Secretary and shall not be brought against the United States.",
    "Such person and not the United States shall be liable for any damages and costs determined in such civil action.",
    "Such civil action shall not be an exclusive remedy with respect to such person.",
    "Subsections (c), (d)(1), and (e) of section 7433 shall not apply."]
  -- US:7422
  | .refundCourtCase =>
    ["No suit or proceeding shall be maintained in any court for the recovery of any internal revenue tax alleged to have been erroneously or illegally assessed or collected, or of any penalty claimed to have been collected without authority, or of any sum alleged to have been excessive or in any manner wrongfully collected, until a claim for refund or credit has been duly filed with the Secretary, according to the provisions of law in that regard, and the regulations of the Secretary established in pursuance thereof.",
    "Such suit or proceeding may be maintained whether or not such tax, penalty, or sum has been paid under protest or duress.",
    "A suit against any officer or employee of the United States (or former officer or employee) or his personal representative for the recovery of any internal revenue tax alleged to have been erroneously or illegally assessed or collected, or of any penalty claimed to have been collected without authority, or of any sum alleged to have been excessive or in any manner wrongfully collected shall be treated as if the United States had been a party to such suit in applying the doctrine of res judicata in all suits in respect of any internal revenue tax, and in all proceedings in the Tax Court and on review of decisions of the Tax Court.",
    "The credit of an overpayment of any tax in satisfaction of any tax liability shall, for the purpose of any suit for refund of such tax liability so satisfied, be deemed to be a payment in respect of such tax liability at the time such credit is allowed.",
    "If the Secretary prior to the hearing of a suit brought by a taxpayer in a district court or the United States Court of Federal Claims for the recovery of any income tax, estate tax, gift tax, or tax imposed by chapter 41, 42, 43, or 44 (or any penalty relating to such taxes) mails to the taxpayer a notice that a deficiency has been determined in respect of the tax which is the subject matter of taxpayer’s suit, the proceedings in taxpayer’s suit shall be stayed during the period of time in which the taxpayer may file a petition with the Tax Court for a redetermination of the asserted deficiency, and for 60 days thereafter. If the taxpayer files a petition with the Tax Court, the district court or the United States Court of Federal Claims, as the case may be, shall lose jurisdiction of taxpayer’s suit to whatever extent jurisdiction is acquired by the Tax Court of the subject matter of taxpayer’s suit for refund. If the taxpayer does not file a petition with the Tax Court for a redetermination of the asserted deficiency, the United States may counterclaim in the taxpayer’s suit, or intervene in the event of a suit as described in subsection (c) (relating to suits against officers or employees of the United States), within the period of the stay of proceedings notwithstanding that the time for such pleading may have otherwise expired. The taxpayer shall have the burden of proof with respect to the issues raised by such counterclaim or intervention of the United States except as to the issue of whether the taxpayer has been guilty of fraud with intent to evade tax. This subsection shall not apply to a suit by a taxpayer which, prior to the date of enactment of this title, is commenced, instituted, or pending in a district court or the United States Court of Federal Claims for the recovery of any income tax, estate tax, or gift tax (or any penalty relating to such taxes).",
    "A suit or proceeding referred to in subsection (a) may be maintained only against the United States and not against any officer or employee of the United States (or former officer or employee) or his personal representative. Such suit or proceeding may be maintained against the United States notwithstanding the provisions of section 2502 of title 28 of the United States Code (relating to aliens’ privilege to sue) and notwithstanding the provisions of section 1502 of such title 28 (relating to certain treaty cases).",
    "If a suit or proceeding brought in a United States district court against an officer or employee of the United States (or former officer or employee) or his personal representative is improperly brought solely by virtue of paragraph (1), the court shall order, upon such terms as are just, that the pleadings be amended to substitute the United States as a party for such officer or employee as of the time such action commenced, upon proper service of process on the United States. Such suit or proceeding shall upon request by the United States be transferred to the district or division where it should have been brought if such action initially had been brought against the United States.",
    "With respect to any taxable event, payment of the full amount of the first tier tax shall constitute sufficient payment in order to maintain an action under this section with respect to the second tier tax.",
    "For purposes of subparagraph (A), the terms “taxable event”, “first tier tax”, and “second tier tax” have the respective meanings given to such terms by section 4963.",
    "No suit may be maintained under this section for the credit or refund of any tax imposed under section 4941, 4942, 4943, 4944, 4945, 4951, 4952, 4955, 4958, 4971, or 4975 with respect to any act (or failure to act) giving rise to liability for tax under such sections, unless no other suit has been maintained for credit or refund of, and no petition has been filed in the Tax Court with respect to a deficiency in, any other tax imposed by such sections with respect to such act (or failure to act).",
    "For purposes of this section, any suit for the credit or refund of any tax imposed under section 4941, 4942, 4943, 4944, 4945, 4951, 4952, 4955, 4958, 4971, or 4975 with respect to any act (or failure to act) giving rise to liability for tax under such sections, shall constitute a suit to determine all questions with respect to any other tax imposed with respect to such act (or failure to act) under such sections, and failure by the parties to such suit to bring any such question before the Court shall constitute a bar to such question.",
    "",
    "No action or proceeding may be brought in the United States Court of Federal Claims for any refund or credit of a penalty imposed by section 6700 (relating to penalty for promoting abusive tax shelters, etc.) or section 6701 (relating to penalties for aiding and abetting understatement of tax liability).",
    "The district courts of the United States and the United States Court of Federal Claims shall not fail to have jurisdiction over any action brought by the representative of an estate to which this subsection applies to determine the correct amount of the estate tax liability of such estate (or for any refund with respect thereto) solely because the full amount of such liability has not been paid by reason of an election under section 6166 with respect to such estate.",
    "This subsection shall apply to any estate if, as of the date the action is filed—",
    "no portion of the installments payable under section 6166 have been accelerated;",
    "all such installments the due date for which is on or before the date the action is filed have been paid;",
    "there is no case pending in the Tax Court with respect to the tax imposed by section 2001 on the estate and, if a notice of deficiency under section 6212 with respect to such tax has been issued, the time for filing a petition with the Tax Court with respect to such notice has expired; and",
    "no proceeding for declaratory judgment under section 7479 is pending.",
    "If the court redetermines under paragraph (1) the estate tax liability of an estate, no part of such liability which is disallowed by a decision of such court which has become final may be collected by the Secretary, and amounts paid in excess of the installments determined by the court as currently due and payable shall be refunded.",
    "For provisions relating generally to claims for refund or credit, see chapter 65 (relating to abatements, credit, and refund) and chapter 66 (relating to limitations).",
    "For duty of United States attorneys to defend suits, see section 507 of Title 28 of the United States Code.",
    "For jurisdiction of United States district courts, see section 1346 of Title 28 of the United States Code.",
    "For payment by the Treasury of judgments against internal revenue officers or employees, upon certificate of probable cause, see section 2006 of Title 28 of the United States Code."]
  -- US:7425
  | .publicLienSale =>
    ["If the United States is not joined as a party, a judgment in any civil action or suit described in subsection (a) of section 2410 of title 28 of the United States Code, or a judicial sale pursuant to such a judgment, with respect to property on which the United States has or claims a lien under the provisions of this title—",
    "shall be made subject to and without disturbing the lien of the United States, if notice of such lien has been filed in the place provided by law for such filing at the time such action or suit is commenced, or",
    "shall have the same effect with respect to the discharge or divestment of such lien of the United States as may be provided with respect to such matters by the local law of the place where such property is situated, if no notice of such lien has been filed in the place provided by law for such filing at the time such action or suit is commenced or if the law makes no provision for such filing.",
    "If a judicial sale of property pursuant to a judgment in any civil action or suit to which the United States is not a party discharges a lien of the United States arising under the provisions of this title, the United States may claim, with the same priority as its lien had against the property sold, the proceeds (exclusive of costs) of such sale at any time before the distribution of such proceeds is ordered.",
    "Notwithstanding subsection (a) a sale of property on which the United States has or claims a lien, or a title derived from enforcement of a lien, under the provisions of this title, made pursuant to an instrument creating a lien on such property, pursuant to a confession of judgment on the obligation secured by such an instrument, or pursuant to a nonjudicial sale under a statutory lien on such property—",
    "shall, except as otherwise provided, be made subject to and without disturbing such lien or title, if notice of such lien was filed or such title recorded in the place provided by law for such filing or recording more than 30 days before such sale and the United States is not given notice of such sale in the manner prescribed in subsection (c)(1); or",
    "shall have the same effect with respect to the discharge or divestment of such lien or such title of the United States, as may be provided with respect to such matters by the local law of the place where such property is situated, if—",
    "notice of such lien or such title was not filed or recorded in the place provided by law for such filing more than 30 days before such sale,",
    "the law makes no provision for such filing, or",
    "notice of such sale is given in the manner prescribed in subsection (c)(1).",
    "Notice of a sale to which subsection (b) applies shall be given (in accordance with regulations prescribed by the Secretary) in writing, by registered or certified mail or by personal service, not less than 25 days prior to such sale, to the Secretary.",
    "Notwithstanding the notice requirement of subsection (b)(2)(C), a sale described in subsection (b) of property shall discharge or divest such property of the lien or title of the United States if the United States consents to the sale of such property free of such lien or title.",
    "Notwithstanding the notice requirement of subsection (b)(2)(C), a sale described in subsection (b) of property liable to perish or become greatly reduced in price or value by keeping, or which cannot be kept without great expense, shall discharge or divest such property of the lien or title of the United States if notice of such sale is given (in accordance with regulations prescribed by the Secretary) in writing, by registered or certified mail or by personal service, to the Secretary before such sale. The proceeds (exclusive of costs) of such sale shall be held as a fund subject to the liens and claims of the United States, in the same manner and with the same priority as such liens and claims had with respect to the property sold, for not less than 30 days after the date of such sale.",
    "For purposes of subsection (b), a sale of property includes any forfeiture of a land sales contract.",
    "In the case of a sale of real property to which subsection (b) applies to satisfy a lien prior to that of the United States, the Secretary may redeem such property within the period of 120 days from the date of such sale or the period allowable for redemption under local law, whichever is longer.",
    "In any case in which the United States redeems real property pursuant to paragraph (1), the amount to be paid for such property shall be the amount prescribed by subsection (d) of section 2410 of title 28 of the United States Code.",
    "In any case in which real property is redeemed by the United States pursuant to this subsection, the Secretary shall apply to the officer designated by local law, if any, for the documents necessary to evidence the fact of redemption and to record title to such property in the name of the United States. If no such officer is designated by local law or if such officer fails to issue such documents, the Secretary shall execute a certificate of redemption therefor.",
    "The Secretary shall, without delay, cause such documents or certificate to be duly recorded in the proper registry of deeds. If the State in which the real property redeemed by the United States is situated has not by law designated an office in which such certificate may be recorded, the Secretary shall file such certificate in the office of the clerk of the United States district court for the judicial district in which such property is situated.",
    "A certificate of redemption executed by the Secretary shall constitute prima facie evidence of the regularity of such redemption and shall, when recorded, transfer to the United States all the rights, title, and interest in and to such property acquired by the person from whom the United States redeems such property by virtue of the sale of such property."]
  -- US:7426
  | .nondebtorRelief =>
    ["If a levy has been made on property or property has been sold pursuant to a levy, any person (other than the person against whom is assessed the tax out of which such levy arose) who claims an interest in or lien on such property and that such property was wrongfully levied upon may bring a civil action against the United States in a district court of the United States. Such action may be brought without regard to whether such property has been surrendered to or sold by the Secretary.",
    "If property has been sold pursuant to a levy, any person (other than the person against whom is assessed the tax out of which such levy arose) who claims an interest in or lien on such property junior to that of the United States and to be legally entitled to the surplus proceeds of such sale may bring a civil action against the United States in a district court of the United States.",
    "If property has been sold pursuant to an agreement described in section 6325(b)(3) (relating to substitution of proceeds of sale), any person who claims to be legally entitled to all or any part of the amount held as a fund pursuant to such agreement may bring a civil action against the United States in a district court of the United States.",
    "If a certificate of discharge is issued to any person under section 6325(b)(4) with respect to any property, such person may, within 120 days after the day on which such certificate is issued, bring a civil action against the United States in a district court of the United States for a determination of whether the value of the interest of the United States (if any) in such property is less than the value determined by the Secretary. No other action may be brought by such person for such a determination.",
    "The district court shall have jurisdiction to grant only such of the following forms of relief as may be appropriate in the circumstances:",
    "If a levy or sale would irreparably injure rights in property which the court determines to be superior to rights of the United States in such property, the court may grant an injunction to prohibit the enforcement of such levy or to prohibit such sale.",
    "If the court determines that such property has been wrongfully levied upon, the court may—",
    "order the return of specific property if the United States is in possession of such property;",
    "grant a judgment for the amount of money levied upon; or",
    "if such property was sold, grant a judgment for an amount not exceeding the greater of—",
    "the amount received by the United States from the sale of such property, or",
    "the fair market value of such property immediately before the levy.",
    "For the purposes of subparagraph (C), if the property was declared purchased by the United States at a sale pursuant to section 6335(e) (relating to manner and conditions of sale), the United States shall be treated as having received an amount equal to the minimum price determined pursuant to such section or (if larger) the amount received by the United States from the resale of such property.",
    "If the court determines that the interest or lien of any party to an action under this section was transferred to the proceeds of a sale of such property, the court may grant a judgment in an amount equal to all or any part of the amount of the surplus proceeds of such sale.",
    "If the court determines that a party has an interest in or lien on the amount held as a fund pursuant to an agreement described in section 6325(b)(3) (relating to substitution of proceeds of sale), the court may grant a judgment in an amount equal to all or any part of the amount of such fund.",
    "If the court determines that the Secretary’s determination of the value of the interest of the United States in the property for purposes of section 6325(b)(4) exceeds the actual value of such interest, the court shall grant a judgment ordering a refund of the amount deposited, and a release of the bond, to the extent that the aggregate of the amounts thereof exceeds such value determined by the court.",
    "For purposes of an adjudication under this section, the assessment of tax upon which the interest or lien of the United States is based shall be conclusively presumed to be valid.",
    "No action may be maintained against any officer or employee of the United States (or former officer or employee) or his personal representative with respect to any acts for which an action could be maintained under this section.",
    "If an action, which could be brought against the United States under this section, is improperly brought against any officer or employee of the United States (or former officer or employee) or his personal representative, the court shall order, upon such terms as are just, that the pleadings be amended to substitute the United States as a party for such officer or employee as of the time such action was commenced upon proper service of process on the United States.",
    "The provisions of section 7422(a) (relating to prohibition of suit prior to filing claim for refund) shall not apply to actions under this section.",
    "Interest shall be allowed at the overpayment rate established under section 6621—",
    "in the case of a judgment pursuant to subsection (b)(2)(B), from the date the Secretary receives the money wrongfully levied upon to the date of payment of such judgment;",
    "in the case of a judgment pursuant to subsection (b)(2)(C), from the date of the sale of the property wrongfully levied upon to the date of payment of such judgment; and",
    "in the case of a judgment pursuant to subsection (b)(5) which orders a refund of any amount, from the date the Secretary received such amount to the date of payment of such judgment.",
    "Notwithstanding subsection (b), if, in any action brought under this section, there is a finding that any officer or employee of the Internal Revenue Service recklessly or intentionally, or by reason of negligence, disregarded any provision of this title the defendant shall be liable to the plaintiff in an amount equal to the lesser of $1,000,000 ($100,000 in the case of negligence) or the sum of—",
    "actual, direct economic damages sustained by the plaintiff as a proximate result of the reckless or intentional or negligent disregard of any provision of this title by the officer or employee (reduced by any amount of such damages awarded under subsection (b)); and",
    "the costs of the action.",
    "The rules of section 7433(d) shall apply for purposes of this subsection.",
    "Claims pursuant to this section shall be payable out of funds appropriated under section 1304 of title 31 , United States Code.",
    "For period of limitation, see section 6532(c)."]
  -- US:7428
  | .organizationPetition =>
    ["In a case of actual controversy involving—",
    "a determination by the Secretary—",
    "with respect to the initial qualification or continuing qualification of an organization as an organization described in section 501(c)(3) which is exempt from tax under section 501(a) or as an organization described in section 170(c)(2),",
    "with respect to the initial classification or continuing classification of an organization as a private foundation (as defined in section 509(a)),",
    "with respect to the initial classification or continuing classification of an organization as a private operating foundation (as defined in section 4942(j)(3)),",
    "with respect to the initial classification or continuing classification of a cooperative as an organization described in section 521(b) which is exempt from tax under section 521(a), or",
    "with respect to the initial qualification or continuing qualification of an organization as an organization described in section 501(c) (other than paragraph (3)) or 501(d) and exempt from tax under section 501(a), or",
    "a failure by the Secretary to make a determination with respect to an issue referred to in paragraph (1),",
    "upon the filing of an appropriate pleading, the United States Tax Court, the United States Court of Federal Claims, or the district court of the United States for the District of Columbia may make a declaration with respect to such initial qualification or continuing qualification or with respect to such initial classification or continuing classification. Any such declaration shall have the force and effect of a decision of the Tax Court or a final judgment or decree of the district court or the Court of Federal Claims, as the case may be, and shall be reviewable as such. For purposes of this section, a determination with respect to a continuing qualification or continuing classification includes any revocation of or other change in a qualification or classification.",
    "A pleading may be filed under this section only by the organization the qualification or classification of which is at issue.",
    "A declaratory judgment or decree under this section shall not be issued in any proceeding unless the Tax Court, the Court of Federal Claims, or the district court of the United States for the District of Columbia determines that the organization involved has exhausted administrative remedies available to it within the Internal Revenue Service. An organization requesting the determination of an issue referred to in subsection (a)(1) shall be deemed to have exhausted its administrative remedies with respect to a failure by the Secretary to make a determination with respect to such issue at the expiration of 270 days after the date on which the request for such determination was made if the organization has taken, in a timely manner, all reasonable steps to secure such determination.",
    "If the Secretary sends by certified or registered mail notice of his determination with respect to an issue referred to in subsection (a)(1) to the organization referred to in paragraph (1), no proceeding may be initiated under this section by such organization unless the pleading is filed before the 91st day after the date of such mailing.",
    "No action may be brought under this section with respect to any revocation of status described in section 6033(j)(1).",
    "If—",
    "the issue referred to in subsection (a)(1) involves the revocation of a determination that the organization is described in section 170(c)(2),",
    "a proceeding under this section is initiated within the time provided by subsection (b)(3), and",
    "either—",
    "a decision of the Tax Court has become final (within the meaning of section 7481), or",
    "a judgment of the district court of the United States for the District of Columbia has been entered, or",
    "a judgment of the Court of Federal Claims has been entered,",
    "and such decision or judgment, as the case may be, determines that the organization was not described in section 170(c)(2),",
    "then, notwithstanding such decision or judgment, such organization shall be treated as having been described in section 170(c)(2) for purposes of section 170 for the period beginning on the date on which the notice of the revocation was published and ending on the date on which the court first determined in such proceeding that the organization was not described in section 170(c)(2).",
    "Paragraph (1) shall apply only—",
    "with respect to individuals, and only to the extent that the aggregate of the contributions made by any individual to or for the use of the organization during the period specified in paragraph (1) does not exceed $1,000 (for this purpose treating a husband and wife as one contributor), and",
    "with respect to organizations described in section 170(c)(2) which are exempt from tax under section 501(a) (for this purpose excluding any such organization with respect to which there is pending a proceeding to revoke the determination under section 170(c)(2)).",
    "This subsection shall not apply to any individual who was responsible, in whole or in part, for the activities (or failures to act) on the part of the organization which were the basis for the revocation.",
    "In any action brought under this section in the district court of the United States for the District of Columbia, a subpoena requiring the attendance of a witness at a trial or hearing may be served at any place in the United States."]
  -- US:7436
  | .workerPetition =>
    ["If, in connection with an audit of any person, there is an actual controversy involving a determination by the Secretary as part of an examination that—",
    "one or more individuals performing services for such person are employees of such person for purposes of subtitle C, or",
    "such person is not entitled to the treatment under subsection (a) of section 530 of the Revenue Act of 1978 with respect to such an individual,",
    "upon the filing of an appropriate pleading, the Tax Court may determine whether such a determination by the Secretary is correct and the proper amount of employment tax under such determination. Any such redetermination by the Tax Court shall have the force and effect of a decision of the Tax Court and shall be reviewable as such.",
    "A pleading may be filed under this section only by the person for whom the services are performed.",
    "If the Secretary sends by certified or registered mail notice to the petitioner of a determination by the Secretary described in subsection (a), no proceeding may be initiated under this section with respect to such determination unless the pleading is filed before the 91st day after the date of such mailing.",
    "If, during the pendency of any proceeding brought under this section, the petitioner changes his treatment for employment tax purposes of any individual whose employment status as an employee is involved in such proceeding (or of any individual holding a substantially similar position) to treatment as an employee, such change shall not be taken into account in the Tax Court’s determination under this section.",
    "At the option of the petitioner, concurred in by the Tax Court or a division thereof before the hearing of the case, proceedings under this section may (notwithstanding the provisions of section 7453) be conducted subject to the rules of evidence, practice, and procedure applicable under section 7463 if the amount of employment taxes placed in dispute is $50,000 or less for each calendar quarter involved.",
    "A decision entered in any proceeding conducted under this subsection shall not be reviewed in any other court and shall not be treated as a precedent for any other case not involving the same petitioner and the same determinations.",
    "Rules similar to the rules of the last sentence of subsection (a), and subsections (c), (d), and (e), of section 7463 shall apply to proceedings conducted under this subsection.",
    "The principles of subsections (a), (b), (c), (d), and (f) of section 6213, section 6214(a), section 6215, section 6503(a), section 6512, and section 7481 shall apply to proceedings brought under this section in the same manner as if the Secretary’s determination described in subsection (a) were a notice of deficiency.",
    "Section 7430 shall apply to proceedings brought under this section.",
    "The term “employment tax” means any tax imposed by subtitle C."]
  -- US:7476
  | .retirementPetition =>
    ["In a case of actual controversy involving—",
    "a determination by the Secretary with respect to the initial qualification or continuing qualification of a retirement plan under subchapter D of chapter 1, or",
    "a failure by the Secretary to make a determination with respect to—",
    "such initial qualification, or",
    "such continuing qualification if the controversy arises from a plan amendment or plan termination,",
    "upon the filing of an appropriate pleading, the Tax Court may make a declaration with respect to such initial qualification or continuing qualification. Any such declaration shall have the force and effect of a decision of the Tax Court and shall be reviewable as such. For purposes of this section, a determination with respect to a continuing qualification includes any revocation of or other change in a qualification.",
    "A pleading may be filed under this section only by a petitioner who is the employer, the plan administrator, an employee who has qualified under regulations prescribed by the Secretary as an interested party for purposes of pursuing administrative remedies within the Internal Revenue Service, or the Pension Benefit Guaranty Corporation.",
    "For purposes of this section, the filing of a pleading by any petitioner may be held by the Tax Court to be premature, unless the petitioner establishes to the satisfaction of the court that he has complied with the requirements prescribed by regulations of the Secretary with respect to notice to other interested parties of the filing of the request for a determination referred to in subsection (a).",
    "The Tax Court shall not issue a declaratory judgment or decree under this section in any proceeding unless it determines that the petitioner has exhausted administrative remedies available to him within the Internal Revenue Service. A petitioner shall not be deemed to have exhausted his administrative remedies with respect to a failure by the Secretary to make a determination with respect to initial qualification or continuing qualification of a retirement plan before the expiration of 270 days after the request for such determination was made.",
    "No proceeding may be maintained under this section unless the plan (and, in the case of a controversy involving the continuing qualification of the plan because of an amendment to the plan, the amendment) with respect to which a decision of the Tax Court is sought has been put into effect before the filing of the pleading. A plan or amendment shall not be treated as not being in effect merely because under the plan the funds contributed to the plan may be refunded if the plan (or the plan as so amended) is found to be not qualified.",
    "If the Secretary sends by certified or registered mail notice of his determination with respect to the qualification of the plan to the persons referred to in paragraph (1) (or, in the case of employees referred to in paragraph (1), to any individual designated under regulations prescribed by the Secretary as a representative of such employee), no proceeding may be initiated under this section by any person unless the pleading is filed before the ninety-first day after the day after such notice is mailed to such person (or to his designated representative, in the case of an employee).",
    "For purposes of this section, the term “retirement plan” means—",
    "a pension, profit-sharing, or stock bonus plan described in section 401(a) or a trust which is part of such a plan, or",
    "an annuity plan described in section 403(a).",
    "For provisions concerning intervention by Pension Benefit Guaranty Corporation and Secretary of Labor in actions brought under this section and right of Pension Benefit Guaranty Corporation to bring action, see section 3001(c) of subtitle A of title III of the Employee Retirement Income Security Act of 1974."]
  -- US:7477
  | .giftPetition =>
    ["In a case of an actual controversy involving a determination by the Secretary of the value of any gift shown on the return of tax imposed by chapter 12 or disclosed on such return or in any statement attached to such return, upon the filing of an appropriate pleading, the Tax Court may make a declaration of the value of such gift. Any such declaration shall have the force and effect of a decision of the Tax Court and shall be reviewable as such.",
    "A pleading may be filed under this section only by the donor.",
    "The court shall not issue a declaratory judgment or decree under this section in any proceeding unless it determines that the petitioner has exhausted all available administrative remedies within the Internal Revenue Service.",
    "If the Secretary sends by certified or registered mail notice of his determination as described in subsection (a) to the petitioner, no proceeding may be initiated under this section unless the pleading is filed before the 91st day after the date of such mailing."]
  -- US:7478
  | .interestPetition =>
    ["In a case of actual controversy involving—",
    "a determination by the Secretary whether interest on prospective obligations will be excludable from gross income under section 103(a), or",
    "a failure by the Secretary to make a determination with respect to any matter referred to in paragraph (1),",
    "upon the filing of an appropriate pleading, the Tax Court may make a declaration whether interest on such prospective obligations will be excludable from gross income under section 103(a). Any such declaration shall have the force and effect of a decision of the Tax Court and shall be reviewable as such.",
    "A pleading may be filed under this section only by the prospective issuer.",
    "The court shall not issue a declaratory judgment or decree under this section in any proceeding unless it determines that the petitioner has exhausted all available administrative remedies within the Internal Revenue Service. A petitioner shall be deemed to have exhausted its administrative remedies with respect to a failure of the Secretary to make a determination with respect to an issue of obligations at the expiration of 180 days after the date on which the request for such determination was made if the petitioner has taken, in a timely manner, all reasonable steps to secure such determination.",
    "If the Secretary sends by certified or registered mail notice of his determination as described in subsection (a)(1) to the petitioner, no proceeding may be initiated under this section unless the pleading is filed before the 91st day after the date of such mailing."]
  -- US:7479
  | .estatePaymentPetition =>
    ["In a case of actual controversy involving a determination by the Secretary of (or a failure by the Secretary to make a determination with respect to)—",
    "whether an election may be made under section 6166 (relating to extension of time for payment of estate tax where estate consists largely of interest in closely held business) with respect to an estate (or with respect to any property included therein), or",
    "whether the extension of time for payment of tax provided in section 6166(a) has ceased to apply with respect to an estate (or with respect to any property included therein),",
    "upon the filing of an appropriate pleading, the Tax Court may make a declaration with respect to whether such election may be made or whether such extension has ceased to apply. Any such declaration shall have the force and effect of a decision of the Tax Court and shall be reviewable as such.",
    "A pleading may be filed under this section, with respect to any estate, only—",
    "by the executor of such estate, or",
    "by any person who has assumed an obligation to make payments under section 6166 with respect to such estate (but only if each other such person is joined as a party).",
    "The court shall not issue a declaratory judgment or decree under this section in any proceeding unless it determines that the petitioner has exhausted all available administrative remedies within the Internal Revenue Service. A petitioner shall be deemed to have exhausted its administrative remedies with respect to a failure of the Secretary to make a determination at the expiration of 180 days after the date on which the request for such determination was made if the petitioner has taken, in a timely manner, all reasonable steps to secure such determination.",
    "If the Secretary sends by certified or registered mail notice of his determination as described in subsection (a) to the petitioner, no proceeding may be initiated under this section unless the pleading is filed before the 91st day after the date of such mailing.",
    "The 2-year period in section 6532(a)(1) for filing suit for refund after disallowance of a claim shall be suspended during the 90-day period after the mailing of the notice referred to in subsection (b)(3) and, if a pleading has been filed with the Tax Court under this section, until the decision of the Tax Court has become final."]
  -- US:7430
  | .federalTaxCosts =>
    ["In any administrative or court proceeding which is brought by or against the United States in connection with the determination, collection, or refund of any tax, interest, or penalty under this title, the prevailing party may be awarded a judgment or a settlement for—",
    "reasonable administrative costs incurred in connection with such administrative proceeding within the Internal Revenue Service, and",
    "reasonable litigation costs incurred in connection with such court proceeding.",
    "A judgment for reasonable litigation costs shall not be awarded under subsection (a) in any court proceeding unless the court determines that the prevailing party has exhausted the administrative remedies available to such party within the Internal Revenue Service. Any failure to agree to an extension of the time for the assessment of any tax shall not be taken into account for purposes of determining whether the prevailing party meets the requirements of the preceding sentence.",
    "An award under subsection (a) shall be made only for reasonable litigation and administrative costs which are allocable to the United States and not to any other party.",
    "No award for reasonable litigation and administrative costs may be made under subsection (a) with respect to any portion of the administrative or court proceeding during which the prevailing party has unreasonably protracted such proceeding.",
    "An award may be made under subsection (a) by the Internal Revenue Service for reasonable administrative costs only if the prevailing party files an application with the Internal Revenue Service for such costs before the 91st day after the date on which the final decision of the Internal Revenue Service as to the determination of the tax, interest, or penalty is mailed to such party.",
    "For purposes of this section—",
    "The term “reasonable litigation costs” includes—",
    "reasonable court costs, and",
    "based upon prevailing market rates for the kind or quality of services furnished—",
    "the reasonable expenses of expert witnesses in connection with a court proceeding, except that no expert witness shall be compensated at a rate in excess of the highest rate of compensation for expert witnesses paid by the United States,",
    "the reasonable cost of any study, analysis, engineering report, test, or project which is found by the court to be necessary for the preparation of the party’s case, and",
    "reasonable fees paid or incurred for the services of attorneys in connection with the court proceeding, except that such fees shall not be in excess of $125 per hour unless the court determines that a special factor, such as the limited availability of qualified attorneys for such proceeding, the difficulty of the issues presented in the case, or the local availability of tax expertise, justifies a higher rate.",
    "In the case of any calendar year beginning after 1996, the dollar amount referred to in clause (iii) shall be increased by an amount equal to such dollar amount multiplied by the cost-of-living adjustment determined under section 1(f)(3) for such calendar year, by substituting “calendar year 1995” for “calendar year 2016” in subparagraph (A)(ii) thereof. If any dollar amount after being increased under the preceding sentence is not a multiple of $10, such dollar amount shall be rounded to the nearest multiple of $10.",
    "The term “reasonable administrative costs” means—",
    "any administrative fees or similar charges imposed by the Internal Revenue Service, and",
    "expenses, costs, and fees described in paragraph (1)(B), except that any determination made by the court under clause (ii) or (iii) thereof shall be made by the Internal Revenue Service in cases where the determination under paragraph (4)(C) of the awarding of reasonable administrative costs is made by the Internal Revenue Service.",
    "Such term shall only include costs incurred on or after whichever of the following is the earliest: (i) the date of the receipt by the taxpayer of the notice of the decision of the Internal Revenue Service Independent Office of Appeals; (ii) the date of the notice of deficiency; or (iii) the date on which the first letter of proposed deficiency which allows the taxpayer an opportunity for administrative review in the Internal Revenue Service Independent Office of Appeals is sent.",
    "For purposes of paragraphs (1) and (2), fees for the services of an individual (whether or not an attorney) who is authorized to practice before the Tax Court or before the Internal Revenue Service shall be treated as fees for the services of an attorney.",
    "The court may award reasonable attorneys’ fees under subsection (a) in excess of the attorneys’ fees paid or incurred if such fees are less than the reasonable attorneys’ fees because an individual is representing the prevailing party for no fee or for a fee which (taking into account all the facts and circumstances) is no more than a nominal fee. This subparagraph shall apply only if such award is paid to such individual or such individual’s employer.",
    "The term “prevailing party” means any party in any proceeding to which subsection (a) applies (other than the United States or any creditor of the taxpayer involved)—",
    "which—",
    "has substantially prevailed with respect to the amount in controversy, or",
    "has substantially prevailed with respect to the most significant issue or set of issues presented, and",
    "which meets the requirements of the 1st sentence of section 2412(d)(1)(B) of title 28 , United States Code (as in effect on October 22, 1986 ) except to the extent differing procedures are established by rule of court and meets the requirements of section 2412(d)(2)(B) of such title 28 (as so in effect).",
    "A party shall not be treated as the prevailing party in a proceeding to which subsection (a) applies if the United States establishes that the position of the United States in the proceeding was substantially justified.",
    "For purposes of clause (i), the position of the United States shall be presumed not to be substantially justified if the Internal Revenue Service did not follow its applicable published guidance in the administrative proceeding. Such presumption may be rebutted.",
    "In determining for purposes of clause (i) whether the position of the United States was substantially justified, the court shall take into account whether the United States has lost in courts of appeal for other circuits on substantially similar issues.",
    "For purposes of clause (ii), the term “applicable published guidance” means—",
    "regulations, revenue rulings, revenue procedures, information releases, notices, and announcements, and",
    "any of the following which are issued to the taxpayer: private letter rulings, technical advice memoranda, and determination letters.",
    "Any determination under this paragraph as to whether a party is a prevailing party shall be made by agreement of the parties or—",
    "in the case where the final determination with respect to the tax, interest, or penalty is made at the administrative level, by the Internal Revenue Service, or",
    "in the case where such final determination is made by a court, the court.",
    "In applying the requirements of section 2412(d)(2)(B) of title 28 , United States Code, for purposes of subparagraph (A)(ii) of this paragraph—",
    "the net worth limitation in clause (i) of such section shall apply to—",
    "an estate but shall be determined as of the date of the decedent’s death, and",
    "a trust but shall be determined as of the last day of the taxable year involved in the proceeding, and",
    "individuals filing a joint return shall be treated as separate individuals for purposes of clause (i) of such section.",
    "A party to a court proceeding meeting the requirements of subparagraph (A)(ii) shall be treated as the prevailing party if the liability of the taxpayer pursuant to the judgment in the proceeding (determined without regard to interest) is equal to or less than the liability of the taxpayer which would have been so determined if the United States had accepted a qualified offer of the party under subsection (g).",
    "This subparagraph shall not apply to—",
    "any judgment issued pursuant to a settlement; or",
    "any proceeding in which the amount of tax liability is not in issue, including any declaratory judgment proceeding, any proceeding to enforce or quash any summons issued pursuant to this title, and any action to restrain disclosure under section 6110(f).",
    "If this subparagraph applies to any court proceeding—",
    "the determination under clause (i) shall be made by reference to the last qualified offer made with respect to the tax liability at issue in the proceeding; and",
    "reasonable administrative and litigation costs shall only include costs incurred on and after the date of such offer.",
    "This subparagraph shall not apply to a party which is a prevailing party under any other provision of this paragraph.",
    "The term “administrative proceeding” means any procedure or other action before the Internal Revenue Service.",
    "The term “court proceeding” means any civil action brought in a court of the United States (including the Tax Court and the United States Court of Federal Claims).",
    "The term “position of the United States” means—",
    "the position taken by the United States in a judicial proceeding to which subsection (a) applies, and",
    "the position taken in an administrative proceeding to which subsection (a) applies as of the earlier of—",
    "the date of the receipt by the taxpayer of the notice of the decision of the Internal Revenue Service Independent Office of Appeals, or",
    "the date of the notice of deficiency.",
    "An award for reasonable administrative costs shall be payable out of funds appropriated under section 1304 of title 31 , United States Code.",
    "An award for reasonable litigation costs shall be payable in the case of the Tax Court in the same manner as such an award by a district court.",
    "For purposes of this section, in the case of—",
    "multiple actions which could have been joined or consolidated, or",
    "a case or cases involving a return or returns of the same taxpayer (including joint returns of married individuals) which could have been joined in a single court proceeding in the same court,",
    "such actions or cases shall be treated as 1 court proceeding regardless of whether such joinder or consolidation actually occurs, unless the court in which such action is brought determines, in its discretion, that it would be inappropriate to treat such actions or cases as joined or consolidated.",
    "An order granting or denying (in whole or in part) an award for reasonable litigation or administrative costs under subsection (a) in a court proceeding, may be incorporated as a part of the decision or judgment in the court proceeding and shall be subject to appeal in the same manner as the decision or judgment.",
    "A decision granting or denying (in whole or in part) an award for reasonable administrative costs under subsection (a) by the Internal Revenue Service shall be subject to the filing of a petition for review with the Tax Court under rules similar to the rules under section 7463 (without regard to the amount in dispute). If the Secretary sends by certified or registered mail a notice of such decision to the petitioner, no proceeding in the Tax Court may be initiated under this paragraph unless such petition is filed before the 91st day after the date of such mailing.",
    "An order of the Tax Court disposing of a petition under paragraph (2) shall be reviewable in the same manner as a decision of the Tax Court, but only with respect to the matters determined in such order.",
    "For purposes of subsection (c)(4)—",
    "The term “qualified offer” means a written offer which—",
    "is made by the taxpayer to the United States during the qualified offer period;",
    "specifies the offered amount of the taxpayer’s liability (determined without regard to interest);",
    "is designated at the time it is made as a qualified offer for purposes of this section; and",
    "remains open during the period beginning on the date it is made and ending on the earliest of the date the offer is rejected, the date the trial begins, or the 90th day after the date the offer is made.",
    "For purposes of this subsection, the term “qualified offer period” means the period—",
    "beginning on the date on which the first letter of proposed deficiency which allows the taxpayer an opportunity for administrative review in the Internal Revenue Service Independent Office of Appeals is sent, and",
    "ending on the date which is 30 days before the date the case is first set for trial."]
  -- US:7451
  | .petitionOffice =>
    ["The Tax Court is authorized to impose a fee in an amount not in excess of $60 to be fixed by the Tax Court for the filing of any petition.",
    "Notwithstanding any other provision of this title, in any case (including by reason of a lapse in appropriations) in which a filing location is inaccessible or otherwise unavailable to the general public on the date a petition is due, the relevant time period for filing such petition shall be tolled for the number of days within the period of inaccessibility plus an additional 14 days.",
    "For purposes of this subsection, the term “filing location” means—",
    "the office of the clerk of the Tax Court, or",
    "any on-line portal made available by the Tax Court for electronic filing of petitions."]
  -- US:7454
  | .fraudPetitionProof =>
    ["In any proceeding involving the issue whether the petitioner has been guilty of fraud with intent to evade tax, the burden of proof in respect of such issue shall be upon the Secretary.",
    "In any proceeding involving the issue whether a foundation manager (as defined in section 4946(b)) has “knowingly” participated in an act of self-dealing (within the meaning of section 4941), participated in an investment which jeopardizes the carrying out of exempt purposes (within the meaning of section 4944), or agreed to the making of a taxable expenditure (within the meaning of section 4945), or whether the trustee of a trust described in section 501(c)(21) has “knowingly” participated in an act of self-dealing (within the meaning of section 4951) or agreed to the making of a taxable expenditure (within the meaning of section 4952), or whether an organization manager (as defined in section 4955(f)(2)) has “knowingly” agreed to the making of a political expenditure (within the meaning of section 4955), or whether an organization manager (as defined in section 4912(d)(2)) has “knowingly” agreed to the making of disqualifying lobbying expenditures within the meaning of section 4912(b), or whether an organization manager (as defined in section 4958(f)(2)) has “knowingly” participated in an excess benefit transaction (as defined in section 4958(c)), the burden of proof in respect of such issue shall be upon the Secretary.",
    "For provisions relating to burden of proof as to transferee liability, see section 6902(a)."]
  -- US:7456
  | .witnessTestimony =>
    ["For the efficient administration of the functions vested in the Tax Court or any division thereof, any judge or special trial judge of the Tax Court, the clerk of the court or his deputies, as such, or any other employee of the Tax Court designated in writing for the purpose by the chief judge, may administer oaths, and any judge or special trial judge of the Tax Court may examine witnesses and require, by subpoena ordered by the Tax Court or any division thereof and signed by the judge or special trial judge (or by the clerk of the Tax Court or by any other employee of the Tax Court when acting as deputy clerk)—",
    "the attendance and testimony of witnesses, and the production of all necessary returns, books, papers, documents, correspondence, and other evidence, from any place in the United States at any designated place of hearing, or",
    "the taking of a deposition before any designated individual competent to administer oaths under this title. In the case of a deposition the testimony shall be reduced to writing by the individual taking the deposition or under his direction and shall then be subscribed by the deponent.",
    "The Tax Court or any division thereof, upon motion and notice by the Secretary, and upon good cause shown therefor, shall order any foreign corporation, foreign trust or estate, or nonresident alien individual, who has filed a petition with the Tax Court, to produce, or, upon satisfactory proof to the Tax Court or any of its divisions, that the petitioner is unable to produce, to make available to the Secretary, and, in either case, to permit the inspection, copying, or photographing of, such books, records, documents, memoranda, correspondence and other papers, wherever situated, as the Tax Court or any division thereof, may deem relevant to the proceedings and which are in the possession, custody or control of the petitioner, or of any person directly or indirectly under his control or having control over him or subject to the same common control. If the petitioner fails or refuses to comply with any of the provisions of such order, after reasonable time for compliance has been afforded to him, the Tax Court or any division thereof, upon motion, shall make an order striking out pleadings or parts thereof, or dismissing the proceeding or any part thereof, or rendering a judgment by default against the petitioner. For the purpose of this subsection, the term “foreign trust or estate” includes an estate or trust, any fiduciary of which is a foreign corporation or nonresident alien individual; and the term “control” is not limited to legal control.",
    "The Tax Court and each division thereof shall have power to punish by fine or imprisonment, at its discretion, such contempt of its authority, and none other, as—",
    "misbehavior of any person in its presence or so near thereto as to obstruct the administration of justice;",
    "misbehavior of any of its officers in their official transactions; or",
    "disobedience or resistance to its lawful writ, process, order, rule, decree, or command.",
    "It shall have such assistance in the carrying out of its lawful writ, process, order, rule, decree, or command as is available to a court of the United States. The United States marshal for any district in which the Tax Court is sitting shall, when requested by the chief judge of the Tax Court, attend any session of the Tax Court in such district and may otherwise provide, when requested by the chief judge of the Tax Court, for the security of the Tax Court, including the personal protection of Tax Court judges, court officers, witnesses, and other threatened persons in the interests of justice, where criminal intimidation impedes on the functioning of the judicial process or any other official proceeding. The United States Marshals Service retains final authority regarding security requirements for the Tax Court."]
  -- US:7457
  | .witnessPayment =>
    ["Any witness summoned or whose deposition is taken under section 7456 shall receive the same fees and mileage as witnesses in courts of the United States.",
    "Such fees and mileage and the expenses of taking any such deposition shall be paid as follows:",
    "In the case of witnesses for the Secretary, such payments shall be made by the Secretary out of any moneys appropriated for the collection of internal revenue taxes, and may be made in advance.",
    "In the case of any other witnesses, such payments shall be made, subject to rules prescribed by the Tax Court, by the party at whose instance the witness appears or the deposition is taken."]
  -- US:7459
  | .deficiencyRecordOrder =>
    ["A report upon any proceeding instituted before the Tax Court and a decision thereon shall be made as quickly as practicable. The decision shall be made by a judge in accordance with the report of the Tax Court, and such decision so made shall, when entered, be the decision of the Tax Court.",
    "It shall be the duty of the Tax Court and of each division to include in its report upon any proceeding its findings of fact or opinion or memorandum opinion. The Tax Court shall report in writing all its findings of fact, opinions, and memorandum opinions. Subject to such conditions as the Tax Court may by rule provide, the requirements of this subsection and of section 7460 are met if findings of fact or opinion are stated orally and recorded in the transcript of the proceedings.",
    "A decision of the Tax Court (except a decision dismissing a proceeding for lack of jurisdiction) shall be held to be rendered upon the date that an order specifying the amount of the deficiency is entered in the records of the Tax Court or, in the case of a declaratory judgment proceeding under part IV of this subchapter or under section 7428 or in the case of an action brought under section 6234, the date of the court’s order entering the decision. If the Tax Court dismisses a proceeding for reasons other than lack of jurisdiction and is unable from the record to determine the amount of the deficiency determined by the Secretary, or if the Tax Court dismisses a proceeding for lack of jurisdiction, an order to that effect shall be entered in the records of the Tax Court, and the decision of the Tax Court shall be held to be rendered upon the date of such entry.",
    "If a petition for a redetermination of a deficiency has been filed by the taxpayer, a decision of the Tax Court dismissing the proceeding shall be considered as its decision that the deficiency is the amount determined by the Secretary. An order specifying such amount shall be entered in the records of the Tax Court unless the Tax Court cannot determine such amount from the record in the proceeding, or unless the dismissal is for lack of jurisdiction.",
    "If the assessment or collection of any tax is barred by any statute of limitations, the decision of the Tax Court to that effect shall be considered as its decision that there is no deficiency in respect of such tax.",
    "The findings of the Board of Tax Appeals made in connection with any decision prior to February 26, 1926 , shall, notwithstanding the enactment of the Revenue Act of 1926 ( 44 Stat. 9 ), continue to be prima facie evidence of the facts therein stated.",
    "For penalty for taxpayer instituting proceedings before Tax Court merely for delay, see section 6673."]
  -- US:7460
  | .divisionReportReview =>
    ["A division shall hear, and make a determination upon, any proceeding instituted before the Tax Court and any motion in connection therewith, assigned to such division by the chief judge, and shall make a report of any such determination which constitutes its final disposition of the proceeding.",
    "The report of the division shall become the report of the Tax Court within 30 days after such report by the division, unless within such period the chief judge has directed that such report shall be reviewed by the Tax Court. Any preliminary action by a division which does not form the basis for the entry of the final decision shall not be subject to review by the Tax Court except in accordance with such rules as the Tax Court may prescribe. The report of a division shall not be a part of the record in any case in which the chief judge directs that such report shall be reviewed by the Tax Court."]
  -- US:7461
  | .publicRecordOrder =>
    ["Except as provided in subsection (b), all reports of the Tax Court and all evidence received by the Tax Court and its divisions, including a transcript of the stenographic report of the hearings, shall be public records open to the inspection of the public.",
    "The Tax Court may make any provision which is necessary to prevent the disclosure of trade secrets or other confidential information, including a provision that any document or information be placed under seal to be opened only as directed by the court.",
    "After the decision of the Tax Court in any proceeding has become final, the Tax Court may, upon motion of the taxpayer or the Secretary, permit the withdrawal by the party entitled thereto of originals of books, documents, and records, and of models, diagrams, and other exhibits, introduced in evidence before the Tax Court or any division; or the Tax Court may, on its own motion, make such other disposition thereof as it deems advisable."]
  -- US:7463
  | .smallProcedure =>
    ["In the case of any petition filed with the Tax Court for a redetermination of a deficiency where neither the amount of the deficiency placed in dispute, nor the amount of any claimed overpayment, exceeds—",
    "$50,000 for any one taxable year, in the case of the taxes imposed by subtitle A,",
    "$50,000, in the case of the tax imposed by chapter 11,",
    "$50,000 for any one calendar year, in the case of the tax imposed by chapter 12, or",
    "$50,000 for any 1 taxable period (or, if there is no taxable period, taxable event) in the case of any tax imposed by subtitle D which is described in section 6212(a) (relating to a notice of deficiency),",
    "at the option of the taxpayer concurred in by the Tax Court or a division thereof before the hearing of the case, proceedings in the case shall be conducted under this section. Notwithstanding the provisions of section 7453, such proceedings shall be conducted in accordance with such rules of evidence, practice, and procedure as the Tax Court may prescribe. A decision, together with a brief summary of the reasons therefor, in any such case shall satisfy the requirements of sections 7459(b) and 7460.",
    "A decision entered in any case in which the proceedings are conducted under this section shall not be reviewed in any other court and shall not be treated as a precedent for any other case.",
    "In any case in which the proceedings are conducted under this section, notwithstanding the provisions of sections 6214(a) and 6512(b), no decision shall be entered redetermining the amount of a deficiency, or determining an overpayment, except with respect to amounts placed in dispute within the limits described in subsection (a) and with respect to amounts conceded by the parties.",
    "At any time before a decision entered in a case in which the proceedings are conducted under this section becomes final, the taxpayer or the Secretary may request that further proceedings under this section in such case be discontinued. The Tax Court, or the division thereof hearing such case, may, if it finds that (1) there are reasonable grounds for believing that the amount of the deficiency placed in dispute, or the amount of an overpayment, exceeds the applicable jurisdictional amount described in subsection (a), and (2) the amount of such excess is large enough to justify granting such request, discontinue further proceedings in such case under this section. Upon any such discontinuance, proceedings in such case shall be conducted in the same manner as cases to which the provisions of sections 6214(a) and 6512(b) apply.",
    "For purposes of this section, the amount of any deficiency placed in dispute includes additions to the tax, additional amounts, and penalties imposed by chapter 68, to the extent that the procedures described in subchapter B of chapter 63 apply.",
    "At the option of the taxpayer concurred in by the Tax Court or a division thereof before the hearing of the case, proceedings may be conducted under this section (in the same manner as a case described in subsection (a)) in the case of—",
    "a petition to the Tax Court under section 6015(e) in which the amount of relief sought does not exceed $50,000,",
    "an appeal under section 6330(d)(1)(A) to the Tax Court of a determination in which the unpaid tax does not exceed $50,000, and",
    "a petition to the Tax Court under section 6404(h) in which the amount of the abatement sought does not exceed $50,000."]
  -- US:7465
  | .transfereeEvidence =>
    ["For rules of burden of proof in transferee proceedings, see section 6902(a).",
    "For authority of Tax Court to prescribe rules by which a transferee of property of a taxpayer shall be entitled to examine books, records and other evidence, see section 6902(b)."]
  -- US:7466
  | .judicialInquiry =>
    ["The Tax Court shall prescribe rules, consistent with the provisions of chapter 16 of title 28, United States Code, establishing procedures for the filing of complaints with respect to the conduct of any judge or special trial judge of the Tax Court and for the investigation and resolution of such complaints. In investigating and taking action with respect to any such complaint, the Tax Court shall have the powers granted to a judicial council under such chapter.",
    "The provisions of sections 354(b) through 360 of title 28, United States Code, regarding referral or certification to, and petition for review in the Judicial Conference of the United States, and action thereon, shall apply to the exercise by the Tax Court of the powers of a judicial council under subsection (a). The determination pursuant to section 354(b) or 355 of title 28, United States Code, shall be made based on the grounds for removal of a judge from office under section 7443(f), and certification and transmittal by the Conference of any complaint shall be made to the President for consideration under section 7443(f).",
    "In conducting hearings pursuant to subsection (a), the Tax Court may exercise the authority provided under section 1821 of title 28 , United States Code, to pay the fees and allowances described in that section.",
    "The Tax Court shall have the power provided under section 361 of such title 28 to award reimbursement for the reasonable expenses described in that section. Reimbursements under this paragraph shall be made out of any funds appropriated for purposes of the Tax Court."]
  -- US:7471
  | .courtPersonnel =>
    ["The Tax Court may appoint a clerk without regard to the provisions of title 5, United States Code, governing appointments in the competitive service. The clerk shall serve at the pleasure of the Tax Court.",
    "The judges and special trial judges of the Tax Court may appoint employees, in such numbers as the Tax Court may approve, without regard to the provisions of title 5, United States Code, governing appointments in the competitive service. Any such employee shall serve at the pleasure of the appointing judge.",
    "A law clerk appointed under this subsection shall be exempt from the provisions of subchapter I of chapter 63 of title 5, United States Code. Any unused sick leave or annual leave standing to the law clerk’s credit as of the effective date of this subsection shall remain credited to the law clerk and shall be available to the law clerk upon separation from the Federal Government.",
    "The Tax Court may appoint necessary employees without regard to the provisions of title 5, United States Code, governing appointments in the competitive service. Such employees shall be subject to removal by the Tax Court.",
    "The Tax Court may fix and adjust the compensation for the clerk and other employees of the Tax Court without regard to the provisions of chapter 51, subchapter III of chapter 53, or section 5373 of title 5 , United States Code. To the maximum extent feasible, the Tax Court shall compensate employees at rates consistent with those for employees holding comparable positions in courts established under Article III of the Constitution of the United States.",
    "The Tax Court may establish programs for employee evaluations, incentive awards, flexible work schedules, premium pay, and resolution of employee grievances.",
    "The Tax Court shall—",
    "prohibit discrimination on the basis of race, color, religion, age, sex, national origin, political affiliation, marital status, or handicapping condition; and",
    "promulgate procedures for resolving complaints of discrimination by employees and applicants for employment.",
    "The Tax Court may procure the services of experts and consultants under section 3109 of title 5 , United States Code.",
    "Notwithstanding any other provision of law, an individual who is an employee of the Tax Court on the day before the effective date of this subsection and who, as of that day, was entitled to—",
    "appeal a reduction in grade or removal to the Merit Systems Protection Board under chapter 43 of title 5, United States Code,",
    "appeal an adverse action to the Merit Systems Protection Board under chapter 75 of title 5, United States Code,",
    "appeal a prohibited personnel practice described under section 2302(b) of title 5 , United States Code, to the Merit Systems Protection Board under chapter 77 of that title,",
    "make an allegation of a prohibited personnel practice described under section 2302(b) of title 5 , United States Code, with the Office of Special Counsel under chapter 12 of that title for action in accordance with that chapter, or",
    "file an appeal with the Equal Employment Opportunity Commission under part 1614 of title 29 of the Code of Federal Regulations,",
    "shall continue to be entitled to file such appeal or make such an allegation so long as the individual remains an employee of the Tax Court.",
    "Notwithstanding any other provision of law, any employee of the Tax Court who has completed at least 1 year of continuous service under a non-temporary appointment with the Tax Court acquires a competitive status for appointment to any position in the competitive service for which the employee possesses the required qualifications.",
    "Any personnel management system of the Tax Court shall—",
    "include the principles set forth in section 2301(b) of title 5 , United States Code;",
    "prohibit personnel practices prohibited under section 2302(b) of title 5 , United States Code; and",
    "in the case of any individual who would be a preference eligible in the executive branch, provide preference for that individual in a manner and to an extent consistent with preference accorded to preference eligibles in the executive branch.",
    "The employees of the Tax Court shall receive their necessary traveling expenses, and expenses for subsistence while traveling on duty and away from their designated stations, as provided in chapter 57 of title 5, United States Code.",
    "For compensation and travel and subsistence allowances of special trial judges of the Tax Court, see subsections (d) and (e) of section 7443A."]
  -- US:7475
  | .annualPracticeFee =>
    ["The Tax Court is authorized to impose a periodic registration fee on practitioners admitted to practice before such Court. The frequency and amount of such fee shall be determined by the Tax Court, except that such amount may not exceed $30 per year.",
    "The fees described in subsection (a) shall be available to the Tax Court to employ independent counsel to pursue disciplinary matters and to provide services to pro se taxpayers."]
  -- US:7491
  | .credibleProof =>
    ["If, in any court proceeding, a taxpayer introduces credible evidence with respect to any factual issue relevant to ascertaining the liability of the taxpayer for any tax imposed by subtitle A or B, the Secretary shall have the burden of proof with respect to such issue.",
    "Paragraph (1) shall apply with respect to an issue only if—",
    "the taxpayer has complied with the requirements under this title to substantiate any item;",
    "the taxpayer has maintained all records required under this title and has cooperated with reasonable requests by the Secretary for witnesses, information, documents, meetings, and interviews; and",
    "in the case of a partnership, corporation, or trust, the taxpayer is described in section 7430(c)(4)(A)(ii).",
    "Subparagraph (C) shall not apply to any qualified revocable trust (as defined in section 645(b)(1)) with respect to liability for tax for any taxable year ending after the date of the decedent’s death and before the applicable date (as defined in section 645(b)(2)).",
    "Paragraph (1) shall not apply to any issue if any other provision of this title provides for a specific burden of proof with respect to such issue.",
    "In the case of an individual taxpayer, the Secretary shall have the burden of proof in any court proceeding with respect to any item of income which was reconstructed by the Secretary solely through the use of statistical information on unrelated taxpayers.",
    "Notwithstanding any other provision of this title, the Secretary shall have the burden of production in any court proceeding with respect to the liability of any individual for any penalty, addition to tax, or additional amount imposed by this title."]
  -- US:7470A
  | .conferenceFee =>
    ["The chief judge may summon the judges and special trial judges of the Tax Court to an annual judicial conference, at such time and place as the chief judge shall designate, for the purpose of considering the business of the Tax Court and recommending means of improving the administration of justice within the jurisdiction of the Tax Court. The Tax Court shall provide by its rules for representation and active participation at such conferences by persons admitted to practice before the Tax Court and by other persons active in the legal profession.",
    "The Tax Court may impose a reasonable registration fee on persons (other than judges and special trial judges of the Tax Court) participating at judicial conferences convened pursuant to subsection (a). Amounts so received by the Tax Court shall be available to the Tax Court to defray the expenses of such conferences."]
  -- US:7481
  | .finalityOfAppeal =>
    ["Except as provided in subsections (b), (c), and (d), the decision of the Tax Court shall become final—",
    "Upon the expiration of the time allowed for filing a notice of appeal, if no such notice has been duly filed within such time; or",
    "Upon the expiration of the time allowed for filing a petition for certiorari, if the decision of the Tax Court has been affirmed or the appeal dismissed by the United States Court of Appeals and no petition for certiorari has been duly filed; or",
    "Upon the denial of a petition for certiorari, if the decision of the Tax Court has been affirmed or the appeal dismissed by the United States Court of Appeals; or",
    "Upon the expiration of 30 days from the date of issuance of the mandate of the Supreme Court, if such Court directs that the decision of the Tax Court be affirmed or the appeal dismissed.",
    "If the Supreme Court directs that the decision of the Tax Court be modified or reversed, the decision of the Tax Court rendered in accordance with the mandate of the Supreme Court shall become final upon the expiration of 30 days from the time it was rendered, unless within such 30 days either the Secretary or the taxpayer has instituted proceedings to have such decision corrected to accord with the mandate, in which event the decision of the Tax Court shall become final when so corrected.",
    "If the decision of the Tax Court is modified or reversed by the United States Court of Appeals, and if—",
    "the time allowed for filing a petition for certiorari has expired and no such petition has been duly filed, or",
    "the petition for certiorari has been denied, or",
    "the decision of the United States Court of Appeals has been affirmed by the Supreme Court, then the decision of the Tax Court rendered in accordance with the mandate of the United States Court of Appeals shall become final on the expiration of 30 days from the time such decision of the Tax Court was rendered, unless within such 30 days either the Secretary or the taxpayer has instituted proceedings to have such decision corrected so that it will accord with the mandate, in which event the decision of the Tax Court shall become final when so corrected.",
    "If the Supreme Court orders a rehearing; or if the case is remanded by the United States Court of Appeals to the Tax Court for a rehearing, and if—",
    "the time allowed for filing a petition for certiorari has expired and no such petition has been duly filed, or",
    "the petition for certiorari has been denied, or",
    "the decision of the United States Court of Appeals has been affirmed by the Supreme Court,",
    "then the decision of the Tax Court rendered upon such rehearing shall become final in the same manner as though no prior decision of the Tax Court has been rendered.",
    "As used in this section, the term “mandate”, in case a mandate has been recalled prior to the expiration of 30 days from the date of issuance thereof, means the final mandate.",
    "The decision of the Tax Court in a proceeding conducted under section 7436(c) or 7463 shall become final upon the expiration of 90 days after the decision is entered.",
    "Notwithstanding subsection (a), if, within 1 year after the date the decision of the Tax Court becomes final under subsection (a) in a case to which this subsection applies, the taxpayer files a motion in the Tax Court for a redetermination of the amount of interest involved, then the Tax Court may reopen the case solely to determine whether the taxpayer has made an overpayment of such interest or the Secretary has made an underpayment of such interest and the amount thereof.",
    "This subsection shall apply where—",
    "an assessment has been made by the Secretary under section 6215 which includes interest as imposed by this title, and",
    "the taxpayer has paid the entire amount of the deficiency plus interest claimed by the Secretary, and",
    "the Tax Court finds under section 6512(b) that the taxpayer has made an overpayment.",
    "If the Tax Court determines under this subsection that the taxpayer has made an overpayment of interest or that the Secretary has made an underpayment of interest, then that determination shall be treated under section 6512(b)(1) as a determination of an overpayment of tax. An order of the Tax Court redetermining interest, when entered upon the records of the court, shall be reviewable in the same manner as a decision of the Tax Court.",
    "If with respect to a decedent’s estate subject to a decision of the Tax Court—",
    "the time for payment of an amount of tax imposed by chapter 11 is extended under section 6166, and",
    "there is treated as an administrative expense under section 2053 either—",
    "any amount of interest which a decedent’s estate pays on any portion of the tax imposed by section 2001 on such estate for which the time of payment is extended under section 6166, or",
    "interest on any estate, succession, legacy, or inheritance tax imposed by a State on such estate during the period of the extension of time for payment under section 6166,",
    "then, upon a motion by the petitioner in such case in which such time for payment of tax has been extended under section 6166, the Tax Court may reopen the case solely to modify the Court’s decision to reflect such estate’s entitlement to a deduction for such administration expenses under section 2053 and may hold further trial solely with respect to the claim for such deduction if, within the discretion of the Tax Court, such a hearing is deemed necessary. An order of the Tax Court disposing of a motion under this subsection shall be reviewable in the same manner as a decision of the Tax Court, but only with respect to the matters determined in such order."]
  -- US:7482
  | .appealVenue =>
    ["The United States Courts of Appeals (other than the United States Court of Appeals for the Federal Circuit) shall have exclusive jurisdiction to review the decisions of the Tax Court, except as provided in section 1254 of Title 28 of the United States Code, in the same manner and to the same extent as decisions of the district courts in civil actions tried without a jury; and the judgment of any such court shall be final, except that it shall be subject to review by the Supreme Court of the United States upon certiorari, in the manner provided in section 1254 of Title 28 of the United States Code.",
    "When any judge of the Tax Court includes in an interlocutory order a statement that a controlling question of law is involved with respect to which there is a substantial ground for difference of opinion and that an immediate appeal from that order may materially advance the ultimate termination of the litigation, the United States Court of Appeals may, in its discretion, permit an appeal to be taken from such order, if application is made to it within 10 days after the entry of such order. Neither the application for nor the granting of an appeal under this paragraph shall stay proceedings in the Tax Court, unless a stay is ordered by a judge of the Tax Court or by the United States Court of Appeals which has jurisdiction of the appeal or a judge of that court.",
    "For purposes of subsections (b) and (c), an order described in this paragraph shall be treated as a decision of the Tax Court.",
    "If a United States Court of Appeals permits an appeal to be taken from an order described in subparagraph (A), except as provided in subsection (b)(2), any subsequent review of the decision of the Tax Court in the proceeding shall be made by such Court of Appeals.",
    "An order of the Tax Court which is entered under authority of section 6213(a) and which resolves a proceeding to restrain assessment or collection shall be treated as a decision of the Tax Court for purposes of this section and shall be subject to the same review by the United States Court of Appeals as a similar order of a district court.",
    "Except as otherwise provided in paragraphs (2) and (3), such decisions may be reviewed by the United States court of appeals for the circuit in which is located—",
    "in the case of a petitioner seeking redetermination of tax liability other than a corporation, the legal residence of the petitioner,",
    "in the case of a corporation seeking redetermination of tax liability, the principal place of business or principal office or agency of the corporation, or, if it has no principal place of business or principal office or agency in any judicial circuit, then the office to which was made the return of the tax in respect of which the liability arises,",
    "in the case of a person seeking a declaratory decision under section 7476, the principal place of business, or principal office or agency of the employer,",
    "in the case of an organization seeking a declaratory decision under section 7428, the principal office or agency of the organization,",
    "in the case of a petition under section 6234, the principal place of business of the partnership,",
    "in the case of a petition under section 6015(e), the legal residence of the petitioner, or",
    "in the case of a petition under section 6320 or 6330—",
    "the legal residence of the petitioner if the petitioner is an individual, and",
    "the principal place of business or principal office or agency if the petitioner is an entity other than an individual.",
    "If for any reason no subparagraph of the preceding sentence applies, then such decisions may be reviewed by the Court of Appeals for the District of Columbia. For purposes of this paragraph, the legal residence, principal place of business, or principal office or agency referred to herein shall be determined as of the time the petition seeking redetermination of tax liability was filed with the Tax Court or as of the time the petition seeking a declaratory decision under section 7428 or 7476, or the petition under section 6234, was filed with the Tax Court.",
    "Notwithstanding the provisions of paragraph (1), such decisions may be reviewed by any United States Court of Appeals which may be designated by the Secretary and the taxpayer by stipulation in writing.",
    "In the case of any decision of the Tax Court in a proceeding under section 7478, such decision may only be reviewed by the Court of Appeals for the District of Columbia.",
    "Upon such review, such courts shall have power to affirm or, if the decision of the Tax Court is not in accordance with law, to modify or to reverse the decision of the Tax Court, with or without remanding the case for a rehearing, as justice may require.",
    "Rules for review of decisions of the Tax Court shall be those prescribed by the Supreme Court under section 2072 of title 28 of the United States Code.",
    "Nothing in section 7483 shall be construed as relieving the petitioner from making or filing such undertakings as the court may require as a condition of or in connection with the review.",
    "The United States Court of Appeals and the Supreme Court shall have the power to require the taxpayer to pay to the United States a penalty in any case where the decision of the Tax Court is affirmed and it appears that the appeal was instituted or maintained primarily for delay or that the taxpayer’s position in the appeal is frivolous or groundless."]
  -- US:7485
  | .stayingSecurity =>
    ["Notwithstanding any provision of law imposing restrictions on the assessment and collection of deficiencies, the review under section 7483 shall not operate as a stay of assessment or collection of any portion of the amount of the deficiency determined by the Tax Court unless a notice of appeal in respect of such portion is duly filed by the taxpayer, and then only if the taxpayer—",
    "on or before the time his notice of appeal is filed has filed with the Tax Court a bond in a sum fixed by the Tax Court not exceeding double the amount of the portion of the deficiency in respect of which the notice of appeal is filed, and with surety approved by the Tax Court, conditioned upon the payment of the deficiency as finally determined, together with any interest, additional amounts, or additions to the tax provided for by law, or",
    "has filed a jeopardy bond under the income or estate tax laws.",
    "If as a result of a waiver of the restrictions on the assessment and collection of a deficiency any part of the amount determined by the Tax Court is paid after the filing of the appeal bond, such bond shall, at the request of the taxpayer, be proportionately reduced.",
    "The condition of subsection (a) shall be satisfied if the partnership duly files notice of appeal from a decision under section 6234 and on or before the time the notice of appeal is filed with the Tax Court, a bond in an amount fixed by the Tax Court is filed, and with surety approved by the Tax Court, conditioned upon the payment of deficiencies attributable to the partnership-related items (as defined in section 6241) to which that decision relates as finally determined, together with any interest, penalties, additional amounts, or additions to the tax provided by law. Unless otherwise stipulated by the parties, the amount fixed by the Tax Court shall be based upon its estimate of the aggregate liability of the parties to the action.",
    "For requirement of additional security notwithstanding this section, see section 7482(c)(3).",
    "For deposit of United States bonds or notes in lieu of sureties, see section 9303 of title 31 , United States Code."]
  -- US:7487
  | .securityLinks =>
    ["For nonreviewability of Tax Court decisions in small claims cases, see section 7463(b).",
    "For authority of the Tax Court to fix fees for transcript of records, see section 7474."]
  -- US:7443
  | .judicialMembers =>
    ["The Tax Court shall be composed of 19 members.",
    "Judges of the Tax Court shall be appointed by the President, by and with the advice and consent of the Senate, solely on the grounds of fitness to perform the duties of the office.",
    "Each judge shall receive salary at the same rate and in the same installments as judges of the district courts of the United States.",
    "For rate of salary and frequency of installment see section 135, title 28, United States Code, and section 5505, title 5, United States Code.",
    "Judges of the Tax Court shall receive necessary traveling expenses, and expenses actually incurred for subsistence while traveling on duty and away from their designated stations, subject to the same limitations in amount as are now or may hereafter be applicable to the United States Court of International Trade.",
    "The term of office of any judge of the Tax Court shall expire 15 years after he takes office.",
    "Judges of the Tax Court may be removed by the President, after notice and opportunity for public hearing, for inefficiency, neglect of duty, or malfeasance in office, but for no other cause.",
    "A judge of the Tax Court removed from office in accordance with subsection (f) shall not be permitted at any time to practice before the Tax Court."]
  -- US:7444
  | .judicialQuorum =>
    ["The Tax Court shall have a seal which shall be judicially noticed.",
    "The Tax Court shall at least biennially designate a judge to act as chief judge.",
    "The chief judge may from time to time divide the Tax Court into divisions of one or more judges, assign the judges of the Tax Court thereto, and in case of a division of more than one judge, designate the chief thereof. If a division, as a result of a vacancy or the absence or inability of a judge assigned thereto to serve thereon, is composed of less than the number of judges designated for the division, the chief judge may assign other judges to the division or direct the division to proceed with the transaction of business without awaiting any additional assignment of judges thereto.",
    "A majority of the judges of the Tax Court or of any division thereof shall constitute a quorum for the transaction of the business of the Tax Court or of the division, respectively. A vacancy in the Tax Court or in any division thereof shall not impair the powers nor affect the duties of the Tax Court or division nor of the remaining judges of the Tax Court or division, respectively."]
  -- US:7447
  | .regularJudicialPay =>
    ["For purposes of this section—",
    "The term “Tax Court” means the United States Tax Court.",
    "The term “judge” means the chief judge or a judge of the Tax Court; but such term does not include any individual performing judicial duties pursuant to subsection (c).",
    "In any determination of length of service as judge there shall be included all periods (whether or not consecutive) during which an individual served as judge, as judge of the Tax Court of the United States, or as a member of the Board of Tax Appeals.",
    "Any judge shall retire upon attaining the age of 70.",
    "Any judge who meets the age and service requirements set forth in the following table may retire: The judge has attained age: And the years of service as a judge are at least: 65 15 66 14 67 13 68 12 69 11 70 10.",
    "Any judge who is not reappointed following the expiration of the term of his office may retire upon the completion of such term, if (A) he has served as a judge of the Tax Court for 15 years or more and (B) not earlier than 9 months preceding the date of the expiration of the term of his office and not later than 6 months preceding such date, he advised the President in writing that he was willing to accept reappointment to the Tax Court.",
    "Any judge who becomes permanently disabled from performing his duties shall retire.",
    "Section 8335(a) of title 5 of the United States Code (relating to automatic separation from the service) shall not apply in respect of judges. Any judge who retires shall be designated “senior judge”.",
    "At or after his retirement, any individual who has elected to receive retired pay under subsection (d) may be called upon by the chief judge of the Tax Court to perform such judicial duties with the Tax Court as may be requested of him for any period or periods specified by the chief judge; except that in the case of any such individual—",
    "the aggregate of such periods in any one calendar year shall not (without his consent) exceed 90 calendar days; and",
    "he shall be relieved of performing such duties during any period in which illness or disability precludes the performance of such duties.",
    "Any act, or failure to act, by an individual performing judicial duties pursuant to this subsection shall have the same force and effect as if it were the act (or failure to act) of a judge of the Tax Court; but any such individual shall not be counted as a judge of the Tax Court for purposes of section 7443(a). Any individual who is performing judicial duties pursuant to this subsection shall be paid the same compensation (in lieu of retired pay) and allowances for travel and other expenses as a judge.",
    "Any individual who—",
    "retires under paragraph (1), (2), or (3) of subsection (b) and elects under subsection (e) to receive retired pay under this subsection shall receive retired pay during any period at a rate which bears the same ratio to the rate of the salary payable to a judge during such period as the number of years he has served as judge bears to 10; except that the rate of such retired pay shall not be more than the rate of such salary for such period; or",
    "retires under paragraph (4) of subsection (b) and elects under subsection (e) to receive retired pay under this subsection shall receive retired pay during any period at a rate—",
    "equal to the rate of the salary payable to a judge during such period if before he retired he had served as a judge not less than 10 years; or",
    "one-half of the rate of the salary payable to a judge during such period if before he retired he had served as a judge less than 10 years.",
    "Such retired pay shall begin to accrue on the day following the day on which his salary as judge ceases to accrue, and shall continue to accrue during the remainder of his life. Retired pay under this subsection shall be paid in the same manner as the salary of a judge. In computing the rate of the retired pay under paragraph (1) of this subsection for any individual who is entitled thereto, that portion of the aggregate number of years he has served as a judge which is a fractional part of 1 year shall be eliminated if it is less than 6 months, or shall be counted as a full year if it is 6 months or more. In computing the rate of the retired pay under paragraph (1) of this subsection for any individual who is entitled thereto, any period during which such individual performs services under subsection (c) on a substantially full-time basis shall be treated as a period during which he has served as a judge.",
    "Any judge may elect to receive retired pay under subsection (d). Such an election—",
    "may be made only while an individual is a judge (except that in the case of an individual who fails to be reappointed as judge at the expiration of a term of office, it may be made at any time before the day after the day on which his successor takes office);",
    "once made, shall be irrevocable;",
    "in the case of any judge other than the chief judge, shall be made by filing notice thereof in writing with the chief judge; and",
    "in the case of the chief judge, shall be made by filing notice thereof in writing with the Office of Personnel Management.",
    "The chief judge shall transmit to the Office of Personnel Management a copy of each notice filed with him under this subsection.",
    "In the case of an individual for whom an election to receive retired pay under subsection (d) is in effect—",
    "If such individual during any calendar year fails to perform judicial duties required of him by subsection (c), such individual shall forfeit all rights to retired pay under subsection (d) for the 1-year period which begins on the 1st day on which he so fails to perform such duties.",
    "If such individual performs (or supervises or directs the performance of) legal or accounting services in the field of Federal taxation for his client, his employer, or any of his employer’s clients, such individual shall forfeit all rights to retired pay under subsection (d) for all periods beginning on or after the 1st day on which he engages in any such activity. The preceding sentence shall not apply to any civil office or employment under the Government of the United States.",
    "If such individual accepts compensation for civil office or employment under the Government of the United States (other than the performance of judicial duties pursuant to subsection (c)), such individual shall forfeit all rights to retired pay under subsection (d) for the period for which such compensation is received.",
    "If any individual makes an election under this paragraph—",
    "paragraphs (1) and (2) (and subsection (c)) shall not apply to such individual beginning on the date such election takes effect, and",
    "the retired pay under subsection (d) payable to such individual for periods beginning on or after the date such election takes effect shall be equal to the retired pay to which such individual would be entitled without regard to this clause at the time of such election.",
    "An election under this paragraph—",
    "may be made by an individual only if such individual meets the age and service requirements for retirement under paragraph (2) of subsection (b),",
    "may be made only during the period during which the individual may make an election to receive retired pay or while the individual is receiving retired pay, and",
    "shall be made in the same manner as the election to receive retired pay.",
    "Such an election, once it takes effect, shall be irrevocable.",
    "Any election under this paragraph shall take effect on the 1st day of the 1st month following the month in which the election is made.",
    "Except as otherwise provided in this subsection, the provisions of the civil service retirement laws (including the provisions relating to the deduction and withholding of amounts from basic pay, salary, and compensation) shall apply in respect of service as a judge (together with other service as an officer or employee to whom such civil service retirement laws apply) as if this section had not been enacted.",
    "In the case of any individual who has filed an election to receive retired pay under subsection (d)—",
    "no annuity or other payment shall be payable to any person under the civil service retirement laws with respect to any service performed by such individual (whether performed before or after such election is filed and whether performed as judge or otherwise);",
    "no deduction for purposes of the Civil Service Retirement and Disability Fund shall be made from retired pay payable to him under subsection (d) or from any other salary, pay, or compensation payable to him, for any period beginning after the day on which such election is filed; and",
    "such individual shall be paid the lump-sum credit computed under sections 8331(8) and 8401(19) of title 5 of the United States Code upon making application therefor with the Office of Personnel Management.",
    "Any judge who becomes permanently disabled from performing his duties shall certify to the President his disability in writing. If the chief judge retires for disability, his retirement shall not take effect until concurred in by the President. If any other judge retires for disability, he shall furnish to the President a certificate of disability signed by the chief judge.",
    "Whenever any judge who becomes permanently disabled from performing his duties does not retire and the President finds that such judge is unable to discharge efficiently all the duties of his office by reason of permanent mental or physical disability and that the appointment of an additional judge is necessary for the efficient dispatch of business, the President shall declare such judge to be retired.",
    "Notwithstanding subsection (e)(2), an individual who has filed an election to receive retired pay under subsection (d) may revoke such election at any time before the first day on which retired pay (or compensation under subsection (c) in lieu of retired pay) would (but for such revocation) begin to accrue with respect to such individual.",
    "Any revocation under this subsection shall be made by filing a notice thereof in writing with the Office of Personnel Management. The Office of Personnel Management shall transmit to the chief judge a copy of each notice filed under this subsection.",
    "In the case of any revocation under this subsection—",
    "for purposes of this section, the individual shall be treated as not having filed an election to receive retired pay under subsection (d),",
    "for purposes of section 7448—",
    "the individual shall be treated as not having filed an election under section 7448(b), and",
    "section 7448(g) shall not apply, and the amount credited to such individual’s account (together with interest at 3 percent per annum, compounded on December 31 of each year to the date on which the revocation is filed) shall be returned to such individual,",
    "no credit shall be allowed for any service as a judge of the Tax Court unless with respect to such service either there has been deducted and withheld the amount required by the civil service retirement laws or there has been deposited in the Civil Service Retirement and Disability Fund an amount equal to the amount so required, with interest,",
    "the Tax Court shall deposit in the Civil Service Retirement and Disability Fund an amount equal to the additional amount it would have contributed to such Fund but for the election under subsection (e), and",
    "if subparagraph (D) is complied with, service on the Tax Court shall be treated as service with respect to which deductions and contributions had been made during the period of service.",
    "A judge of the Tax Court may elect to contribute to the Thrift Savings Fund established by section 8437 of title 5 , United States Code.",
    "An election may be made under this paragraph only during a period provided under section 8432(b) of title 5 , United States Code, for individuals subject to chapter 84 of such title.",
    "Except as otherwise provided in this subsection, the provisions of subchapters III and VII of chapter 84 of title 5, United States Code, shall apply with respect to a judge who makes an election under paragraph (1).",
    "The amount contributed by a judge to the Thrift Savings Fund in any pay period shall not exceed the maximum percentage of such judge’s basic pay for such period as allowable under section 8440f of title 5 , United States Code. Basic pay does not include any retired pay paid pursuant to this section.",
    "No contributions under section 8432(c) of title 5 , United States Code, shall be made for the benefit of a judge who has filed an election to receive retired pay under subsection (e).",
    "Section 8433(b) of title 5 , United States Code, applies with respect to a judge who makes an election under paragraph (1) and who either—",
    "retires under subsection (b), or",
    "ceases to serve as a judge of the Tax Court but does not retire under subsection (b).",
    "Retirement under subsection (b) is a separation from service for purposes of subchapters III and VII of chapter 84 of that title.",
    "The provisions of section 8351(b)(5) of title 5 , United States Code, shall apply with respect to a judge who makes an election under paragraph (1).",
    "Notwithstanding subparagraph (C), if any judge retires under this section, or resigns without having met the age and service requirements set forth under subsection (b)(2), and such judge’s nonforfeitable account balance is less than an amount that the Executive Director of the Federal Retirement Thrift Investment Board prescribes by regulation, the Executive Director shall pay the nonforfeitable account balance to the participant in a single payment.",
    "In the case of a judge who receives a distribution from the Thrift Savings Plan and who later receives retired pay under subsection (d), the retired pay shall be offset by an amount equal to the amount of the distribution which represents the Government’s contribution to the individual’s Thrift Savings Account during years of service as a full-time judicial officer under the Federal Employees Retirement System, without regard to earnings attributable to such amount. Where such an offset would exceed 50 percent of the retired pay to be received in the first year, the offset may be divided equally over the first 2 years in which the individual receives the annuity.",
    "For purposes of the limitation under section 501(a) of the Ethics in Government Act of 1978 (5 U.S.C. App.), 1 1 See References in Text note below. any compensation for teaching approved under section 502(a)(5) of such Act shall not be treated as outside earned income when received by a judge of the United States Tax Court who has retired under subsection (b) for teaching performed during any calendar year for which such a judge has met the requirements of subsection (c), as certified by the chief judge, or has retired under subsection (b)(4)."]
  -- US:7443A
  | .specialAssignments =>
    ["The chief judge may, from time to time, appoint special trial judges who shall proceed under such rules and regulations as may be promulgated by the Tax Court.",
    "The chief judge may assign—",
    "any declaratory judgment proceeding,",
    "any proceeding under section 7463,",
    "any proceeding where neither the amount of the deficiency placed in dispute (within the meaning of section 7463) nor the amount of any claimed overpayment exceeds $50,000,",
    "any proceeding under section 6320 or 6330,",
    "any proceeding under section 7436(c),",
    "any proceeding under section 7623(b)(4), and",
    "any other proceeding which the chief judge may designate,",
    "to be heard by the special trial judges of the court.",
    "The court may authorize a special trial judge to make the decision of the court with respect to any proceeding described in paragraph (1), (2), (3), (4), (5), or (6) of subsection (b), subject to such conditions and review as the court may provide.",
    "Each special trial judge shall receive salary—",
    "at a rate equal to 90 percent of the rate for judges of the Tax Court, and",
    "in the same installments as such judges.",
    "Subsection (d) of section 7443 shall apply to special trial judges subject to such rules and regulations as may be promulgated by the Tax Court."]
  -- US:7447A
  | .specialJudicialPay =>
    ["Any special trial judge appointed pursuant to section 7443A may retire from service as a special trial judge if the individual meets the age and service requirements set forth in the following table: If the special trial judge has attained age: And the years of service as a special trial judge are at least: 65 15 66 14 67 13 68 12 69 11 70 10.",
    "In making any determination of length of service as a special trial judge there shall be included all periods (whether or not consecutive) during which an individual served as a special trial judge",
    "Any special trial judge appointed pursuant to section 7443A who becomes permanently disabled from performing such individual’s duties shall retire from service as a special trial judge.",
    "Any individual who has retired pursuant to subsection (a) may be called upon by the chief judge to perform such judicial duties with the Tax Court as may be requested of such individual for a period or periods specified by the chief judge, except that in the case of any such individual—",
    "the aggregate of such periods in any 1 calendar year shall not (without the consent of such individual) exceed 90 calendar days, and",
    "such individual shall be relieved of performing such duties during any period in which illness or disability precludes the performance of such duties.",
    "Any act, or failure to act, by an individual performing judicial duties pursuant to this subsection shall have the same force and effect as if it were the act (or failure to act) of a special trial judge. Any individual who is performing judicial duties pursuant to this subsection shall be paid the same compensation (in lieu of retired pay) and allowances for travel and other expenses as a special trial judge.",
    "Any individual who retires pursuant to subsection (a) and elects under subsection (e) to receive retired pay under this subsection shall receive retired pay during any period of retirement from service as a special trial judge at a rate which bears the same ratio to the rate of the salary payable to a special trial judge during such period as—",
    "the number of years such individual has served as special trial judge bears to,",
    "15,",
    "except that the rate of such retired pay shall not be more than the rate of such salary for such period.",
    "Any individual who retires pursuant to subsection (b) and elects under subsection (e) to receive retired pay under this subsection shall receive retired pay during any period of retirement from service as a special trial judge—",
    "at a rate equal to the rate of the salary payable to a special trial judge during such period, if the individual had at least 10 years of service as a special trial judge before retirement, and",
    "at a rate equal to ½ the rate described in subparagraph (A), if the individual had fewer than 10 years of service as a special trial judge before retirement.",
    "Retired pay under this subsection shall begin to accrue on the day following the date on which the individual’s salary as a special trial judge ceases to accrue, and shall continue to accrue during the remainder of such individual’s life. Retired pay under this subsection shall be paid in the same manner as the salary of a special trial judge.",
    "In computing the rate of the retired pay for an individual to whom paragraph (1) applies, any portion of the aggregate number of years such individual has served as a special trial judge which is a fractional part of 1 year shall be eliminated if it is less than 6 months, or shall be counted as a full year if it is 6 months or more.",
    "In computing the rate of the retired pay for an individual to whom paragraph (1) applies, any period during which such individual performs services under subsection (c) on a substantially full-time basis shall be treated as a period during which such individual has served as a special trial judge.",
    "Any special trial judge may elect to receive retired pay under subsection (d). Such an election—",
    "may be made only while an individual is a special trial judge (except that in the case of an individual who fails to be reappointed as a special trial judge, such election may be made within 60 days after such individual leaves office as a special trial judge),",
    "once made, shall be irrevocable, and",
    "shall be made by filing notice thereof in writing with the chief judge.",
    "The chief judge shall transmit to the Office of Personnel Management a copy of each notice filed with the chief judge under this subsection.",
    "The rules of subsections (f), (g), (h)(2), (i), and (j), and the first sentence of subsection (h)(1), of section 7447 shall apply to a special trial judge in the same manner as a judge of the Tax Court. For purposes of the preceding sentence, any reference to the President in such subsections shall be applied as if it were a reference to the chief judge."]
  -- US:7448
  | .taxJudicialSurvivors =>
    ["For purposes of this section—",
    "The term “Tax Court” means the United States Tax Court.",
    "The term “judge” means the chief judge or a judge of the Tax Court, including any individual receiving retired pay (or compensation in lieu of retired pay) under section 7447 whether or not performing judicial duties pursuant to section 7447(c).",
    "The term “chief judge” means the chief judge of the Tax Court.",
    "The term “judge’s salary” means the salary of a judge received under section 7443(c), retired pay received under section 7447(d), and compensation (in lieu of retired pay) received under section 7447(c).",
    "The term “special trial judge” means a judicial officer appointed pursuant to section 7443A, including any individual receiving an annuity under chapter 83 or 84 of title 5, United States Code.",
    "The term “special trial judge’s salary” means the salary of a special trial judge received under section 7443A(d), any amount received as an annuity under chapter 83 or 84 of title 5, United States Code.",
    "The term “survivors annuity fund” means the Tax Court judges survivors annuity fund established by this section.",
    "The term “surviving spouse” means a surviving spouse of an individual, who either (A) shall have been married to such individual for at least 2 years immediately preceding his death or (B) is a parent of issue by such marriage, and who has not remarried.",
    "The term “dependent child” means an unmarried child, including a dependent stepchild or an adopted child, who is under the age of 18 years or who because of physical or mental disability is incapable of self-support.",
    "The terms “assassinated” and “assassination” mean the killing of a judge or special trial judge that is motivated by the performance by the judge or special trial judge of his or her official duties.",
    "Any judge may by written election filed while he is a judge (except that in the case of an individual who is not reappointed following expiration of his term of office, it may be made at any time before the day after the day on which his successor takes office) bring himself within the purview of this section. In the case of any judge other than the chief judge the election shall be filed with the chief judge; in the case of the chief judge the election shall be filed as prescribed by the Tax Court.",
    "Any special trial judge may by written election filed with the chief judge elect the application of this section. Such election shall be filed while such individual is a special trial judge.",
    "There shall be deducted and withheld from the salary of each judge or special trial judge electing under subsection (b) a sum equal to 3.5 percent of such judge’s or special trial judge’s salary. The amounts so deducted and withheld from such judge’s or special trial judge’s salary shall, in accordance with such procedure as may be prescribed by the Comptroller General of the United States, be deposited in the Treasury of the United States to the credit of a fund to be known as the “Tax Court judicial officers survivors annuity fund” and said fund is appropriated for the payment of annuities, refunds, and allowances as provided by this section. Each judge or special trial judge electing under subsection (b) shall be deemed thereby to consent and agree to the deductions from his salary as provided in this subsection, and payment less such deductions shall be a full and complete discharge and acquittance of all claims and demands whatsoever for all judicial services rendered by such judge or special trial judge during the period covered by such payment, except the right to the benefits to which he or his survivors shall be entitled under the provisions of this section.",
    "Not later than the close of each fiscal year, there shall be deposited in the Treasury of the United States to the credit of the survivors annuity fund, in accordance with such procedures as may be prescribed by the Comptroller General of the United States, amounts required to reduce to zero the unfunded liability (if any) of such fund. Subject to appropriation Acts, such deposits shall be taken from sums available for such fiscal year for the payment of amounts described in subsection (a)(4) and section 7443A(d), and shall immediately become an integrated part of such fund.",
    "The amount required by subparagraph (A) to be deposited in any fiscal year shall not exceed an amount equal to 11 percent of the aggregate amounts described in subsection (a)(4) and (a)(6) paid during such fiscal year.",
    "For purposes of subparagraph (A), the term “unfunded liability” means the amount estimated by the Secretary to be equal to the excess (as of the close of the fiscal year involved) of—",
    "the present value of all benefits payable from the survivors annuity fund (determined on an annual basis in accordance with section 9503 of title 31 , United States Code), over",
    "the sum of—",
    "the present values of future deductions under subsection (c) and future deposits under subsection (d), plus",
    "the balance in such fund as of the close of such fiscal year.",
    "Amounts appropriated pursuant to this paragraph shall not be credited to the account of any individual for purposes of subsection (g).",
    "Each judge or special trial judge electing under subsection (b) shall deposit, with interest at 3 percent per annum, compounded on December 31 of each year, to the credit of the survivors annuity fund, a sum equal to 3.5 percent of his judge’s or special trial judge’s salary and of his basic salary, pay, or compensation for service as a Senator, Representative, Delegate, or Resident Commissioner in Congress, and for any other civilian service within the purview of sections 8332 and 8411 of title 5 of the United States Code. Each such judge or special trial judge may elect to make such deposits in installments during the continuance of his service as a judge or special trial judge in such amount and under such conditions as may be determined in each instance by the chief judge. Notwithstanding the failure of a judge or special trial judge to make such deposit, credit shall be allowed for the service rendered, but the annuity of the surviving spouse of such judge or special trial judge shall be reduced by an amount equal to 10 percent of the amount of such deposit, computed as of the date of the death of such judge or special trial judge, unless such surviving spouse shall elect to eliminate such service entirely from credit under subsection (n), except that no deposit shall be required from a judge or special trial judge for any year with respect to which deductions from his salary were actually made under the civil service retirement laws and no deposit shall be required for any honorable service in the Army, Navy, Air Force, Marine Corps, or Coast Guard of the United States.",
    "The Secretary of the Treasury shall invest from time to time, in interest-bearing securities of the United States or Federal farm loan bonds, such portions of the survivors annuity fund as in his judgment may not be immediately required for the payment of the annuities, refunds, and allowances as provided in this section. The income derived from such investments shall constitute a part of said fund for the purpose of paying annuities and of carrying out the provisions of subsections (g), (h), and (j).",
    "The amount deposited by or deducted and withheld from the salary of each judge or special trial judge electing to bring himself within the purview of this section for credit to the survivors annuity fund shall be credited to an individual account of such judge or special trial judge.",
    "If the service of any judge or special trial judge electing under subsection (b) terminates other than pursuant to the provisions of section 7447 or if any judge or special trial judge ceases to be married after making the election under subsection (b) and revokes (in a writing filed as provided in subsection (b)) such election, the amount credited to his individual account, together with interest at 3 percent per annum, compounded on December 31 of each year, to the date of his relinquishment of office, shall be returned to him. For the purpose of this section, the service of any judge or special trial judge electing under subsection (b) who is not reappointed following expiration of his term but who, at the time of such expiration, is eligible for and elects to receive retired pay under section 7447 shall be deemed to have terminated pursuant to said section.",
    "If a judge or special trial judge described in paragraph (2) is survived by a surviving spouse but not by a dependent child, there shall be paid to such surviving spouse an annuity beginning with the day of the death of the judge or special trial judge or following the surviving spouse’s attainment of age 50, whichever is the later, in an amount computed as provided in subsection (m).",
    "If a judge or special trial judge described in paragraph (2) is survived by a surviving spouse and dependent child or children, there shall be paid to such surviving spouse an annuity, beginning on the day of the death of the judge or special trial judge, in an amount computed as provided in subsection (m), and there shall also be paid to or on behalf of each such child an immediate annuity equal to the lesser of—",
    "10 percent of the average annual salary of such judge or special trial judge (determined in accordance with subsection (m)), or",
    "20 percent of such average annual salary, divided by the number of such children.",
    "If a judge or special trial judge described in paragraph (2) leaves no surviving spouse but leaves a surviving dependent child or children, there shall be paid to or on behalf of each such child an immediate annuity equal to the lesser of—",
    "20 percent of the average annual salary of such judge or special trial judge (determined in accordance with subsection (m)), or",
    "40 percent of such average annual salary divided by the number of such children.",
    "Paragraph (1) applies to any judge or special trial judge electing under subsection (b)—",
    "who dies while a judge or special trial judge after having rendered at least 18 months of civilian service computed as prescribed in subsection (n), for the last 18 months of which the salary deductions provided for by subsection (c)(1) or the deposits required by subsection (d) have actually been made or the salary deductions required by the civil service retirement laws have actually been made, or",
    "who dies by assassination after having rendered less than 18 months of civilian service computed as prescribed in subsection (n) if, for the period of such service, the salary deductions provided for by subsection (c)(1) or the deposits required by subsection (d) have actually been made.",
    "The annuity payable to a surviving spouse under this subsection shall be terminable upon such surviving spouse’s death or such surviving spouse’s remarriage before attaining age 55.",
    "Any annuity payable to a child under this subsection shall be terminable upon the earliest of—",
    "the child’s attainment of age 18,",
    "the child’s marriage, or",
    "the child’s death,",
    "except that if such child is incapable of self-support by reason of mental or physical disability the child’s annuity shall be terminable only upon death, marriage, or recovery from such disability.",
    "In case of the death of a surviving spouse of a judge or special trial judge leaving a dependent child or children of the judge or special trial judge surviving such spouse, the annuity of such child or children shall be recomputed and paid as provided in paragraph (1)(C).",
    "In any case in which the annuity of a dependent child is terminated under this subsection, the annuities of any remaining dependent child or children based upon the service of the same judge or special trial judge shall be recomputed and paid as though the child whose annuity was so terminated had not survived such judge.",
    "In the case of a survivor of a judge or special trial judge described in paragraph (2)(B), there shall be deducted from the annuities otherwise payable under this section an amount equal to the amount of salary deductions that would have been made if such deductions had been made for 18 months prior to the death of the judge or special trial judge.",
    "Questions of dependency and disability arising under this section shall be determined by the chief judge subject to review only by the Tax Court, the decision of which shall be final and conclusive. The chief judge may order or direct at any time such medical or other examinations as he shall deem necessary to determine the facts relative to the nature and degree of disability of any dependent child who is an annuitant or applicant for annuity under this section, and may suspend or deny any such annuity for failure to submit to any examination so ordered or directed.",
    "The chief judge shall determine whether the killing of a judge or special trial judge was an assassination, subject to review only by the Tax Court. The head of any Federal agency that investigates the killing of a judge or special trial judge shall provide to the chief judge any information that would assist the chief judge in making such a determination.",
    "In any case in which—",
    "a judge or special trial judge electing under subsection (b) shall die while in office (whether in regular active service, retired from such service under section 7447, or receiving any annuity under chapter 83 or 84 of title 5, United States Code), before having rendered 5 years of civilian service computed as prescribed in subsection (n), or after having rendered 5 years of such civilian service but without a survivor or survivors entitled to annuity benefits provided by subsection (h), or",
    "the right of all persons entitled to annuity under subsection (h) based on the service of such judge or special trial judge shall terminate before a valid claim therefor shall have been established,",
    "the total amount credited to the individual account of such judge or special trial judge, with interest at 3 percent per annum, compounded on December 31 of each year, to the date of the death of such judge or special trial judge, shall be paid, upon the establishment of a valid claim therefor, to the person or persons surviving at the date title to the payment arises, in the following order of precedence, and such payment shall be a bar to recovery by any other person:",
    "to the beneficiary or beneficiaries whom the judge or special trial judge may have designated by a writing filed prior to his death with the chief judge, except that in the case of the chief judge such designation shall be by a writing filed by him, prior to his death, as prescribed by the Tax Court;",
    "if there be no such beneficiary, to the surviving spouse of such judge or special trial judge;",
    "if none of the above, to the child or children of such judge or special trial judge and the descendants of any deceased children by representation;",
    "if none of the above, to the parents of such judge or special trial judge or the survivor of them;",
    "if none of the above, to the duly appointed executor or administrator of the estate of such judge or special trial judge; and",
    "if none of the above, to such other next of kin of such judge or special trial judge as may be determined by the chief judge to be entitled under the laws of the domicile of such judge or special trial judge at the time of his death.",
    "Determination as to the surviving spouse, child, or parent of a judge or special trial judge for the purposes of this paragraph shall be made by the chief judge without regard to the definitions in paragraphs (8) and (9) of subsection (a).",
    "In any case in which the annuities of all persons entitled to annuity based upon the service of a judge or special trial judge shall terminate before the aggregate amount of annuity paid equals the total amount credited to the individual account of such judge or special trial judge, with interest at 3 percent per annum, compounded on December 31 of each year, to the date of the death of such judge or special trial judge, the difference shall be paid, upon establishment of a valid claim therefor, in the order of precedence prescribed in paragraph (1).",
    "Any accrued annuity remaining unpaid upon the termination (other than by death) of the annuity of any person based upon the service of a judge or special trial judge shall be paid to such person. Any accrued annuity remaining unpaid upon the death of any person receiving annuity based upon the service of a judge or special trial judge shall be paid, upon the establishment of a valid claim therefor, in the following order of precedence:",
    "to the duly appointed executor or administrator of the estate of such person;",
    "if there is no such executor or administrator payment may be made, after the expiration of thirty days from the date of the death of such person, to such individual or individuals as may appear in the judgment of the chief judge to be legally entitled thereto, and such payment shall be a bar to recovery by any other individual.",
    "Where any payment under this section is to be made to a minor, or to a person mentally incompetent or under other legal disability adjudged by a court of competent jurisdiction, such payment may be made to the person who is constituted guardian or other fiduciary by the law of the State of residence of such claimant or is otherwise legally vested with the care of the claimant or his estate. Where no guardian or other fiduciary of the person under legal disability has been appointed under the laws of the State of residence of the claimant, the chief judge shall determine the person who is otherwise legally vested with the care of the claimant or his estate.",
    "Annuities granted under the terms of this section shall accrue monthly and shall be due and payable in monthly installments on the first business day of the month following the month or other period for which the annuity shall have accrued. None of the moneys mentioned in this section shall be assignable, either in law or in equity, or subject to execution, levy, attachment, garnishment, or other legal process.",
    "The annuity of the surviving spouse of a judge or special trial judge electing under subsection (b) shall be an amount equal to the sum of—",
    "the product of—",
    "1.5 percent of the average annual salary (whether judge’s or special trial judge’s salary or compensation for other allowable service) received by such judge or special trial judge—",
    "for judicial service (including periods in which he received retired pay under section 7447(d), section 7447A(d), or any annuity under chapter 83 or 84 of title 5, United States Code) or for any other prior allowable service during the period of 3 consecutive years in which such judge or special trial judge received the largest such average annual salary, or",
    "in the case of a judge or special trial judge who has served less than 3 years, during the total period of such service prior to such judge’s or special trial judge’s death, multiplied by the sum of, multiplied by 1 1 So in original.",
    "the sum of—",
    "the judge’s or special trial judge’s years of such judicial service,",
    "the judge’s or special trial judge’s years of prior allowable service as a Senator, Representative, Delegate, or Resident Commissioner in Congress,",
    "the judge’s or special trial judge’s years of prior allowable service performed as a member of the Armed Forces of the United States, and",
    "the judge’s or special trial judge’s years, not exceeding 15, of prior allowable service performed as a congressional employee (as defined in section 2107 of title 5 of the United States Code), plus",
    "three-fourths of 1 percent of such average annual salary multiplied by the judge’s years of any other prior allowable service,",
    "except that such annuity shall not exceed an amount equal to 50 percent of such average annual salary, nor be less than an amount equal to 25 percent of such average annual salary, and shall be further reduced in accordance with subsection (d) (if applicable). In determining the period of 3 consecutive years referred to in the preceding sentence, there may not be taken into account any period for which an election under section 7447(f)(4) is in effect.",
    "Subject to the provisions of subsection (d), the years of service of a judge or special trial judge which are allowable as the basis for calculating the amount of the annuity of his surviving spouse shall include his years of service as a member of the United States Board of Tax Appeals, as a judge or special trial judge of the Tax Court of the United States, and as a judge or special trial judge of the Tax Court, his years of service pursuant to any appointment under section 7443A, his years of service as a Senator, Representative, Delegate, or Resident Commissioner in Congress, his years of active service as a member of the Armed Forces of the United States not exceeding 5 years in the aggregate and not including any such service for which credit is allowed for the purposes of retirement or retired pay under any other provision of law, and his years of any other civilian service within the purview of sections 8332 and 8411 of title 5 of the United States Code.",
    "Nothing contained in this section shall be construed to prevent a surviving spouse eligible therefor from simultaneously receiving an annuity under this section and any annuity to which such spouse would otherwise be entitled under any other law without regard to this section, but in computing such other annuity service used in the computation of such spouse’s annuity under this section shall not be credited.",
    "The chief judge shall submit to the President annual estimates of the expenditures and appropriations necessary for the maintenance and operation of the survivors annuity fund, and such supplemental and deficiency estimates as may be required from time to time for the same purposes, according to law. The chief judge shall cause periodic examinations of the survivors annuity fund to be made by an actuary, who may be an actuary employed by another department of the Government temporarily assigned for the purpose, and whose findings and recommendations shall be transmitted by the chief judge to the Tax Court.",
    "In the case of a judge who dies within 6 months after the date of enactment of this section after having rendered at least 5 years of civilian service computed as prescribed in subsection (n), but without having made an election as provided in subsection (b), an annuity shall be paid to his surviving spouse and surviving dependents as is provided in this section, as if such judge had elected on the day of his death to bring himself within the purview of this section but had not made the deposit provided for by subsection (d). An annuity shall be payable under this section computed upon the basis of the actual length of service as a judge and other allowable service of the judge and subject to the reduction required by subsection (d) even though no deposit has been made, as required by subsection (h) with respect to any of such service.",
    "Any judge electing under subsection (b) shall, at the time of such election, waive all benefits under the civil service retirement laws. Such a waiver shall be made in the same manner and shall have the same force and effect as an election filed under section 7447(e).",
    "Each time that an increase is made under section 8340(b) of title 5 , United States Code, in annuities payable under subchapter III of chapter 83 of that title, each annuity payable from the survivors annuity fund under this section shall be increased at the same time by the same percentage by which annuities are increased under such section 8340(b).",
    "Funds necessary to carry out the provisions of this section may be appropriated out of any money in the Treasury not otherwise appropriated.",
    "In the case of a judge or special trial judge who is assassinated, an annuity shall be paid under this section notwithstanding a survivor’s eligibility for or receipt of benefits under chapter 81 of title 5, United States Code, except that the annuity for which a surviving spouse is eligible under this section shall be reduced to the extent that the total benefits paid under this section and chapter 81 of that title for any year would exceed the current salary for that year of the office of the judge or special trial judge."]
  -- US:7501
  | .trustMoney =>
    ["Whenever any person is required to collect or withhold any internal revenue tax from any other person and to pay over such tax to the United States, the amount of tax so collected or withheld shall be held to be a special fund in trust for the United States. The amount of such fund shall be assessed, collected, and paid in the same manner and subject to the same provisions and limitations (including penalties) as are applicable with respect to the taxes from which such fund arose.",
    "For penalties applicable to violations of this section, see sections 6672 and 7202."]
  -- US:7502
  | .deemedDelivery =>
    ["If any return, claim, statement, or other document required to be filed, or any payment required to be made, within a prescribed period or on or before a prescribed date under authority of any provision of the internal revenue laws is, after such period or such date, delivered by United States mail to the agency, officer, or office with which such return, claim, statement, or other document is required to be filed, or to which such payment is required to be made, the date of the United States postmark stamped on the cover in which such return, claim, statement, or other document, or payment, is mailed shall be deemed to be the date of delivery or the date of payment, as the case may be.",
    "This subsection shall apply only if—",
    "the postmark date falls within the prescribed period or on or before the prescribed date—",
    "for the filing (including any extension granted for such filing) of the return, claim, statement, or other document, or",
    "for making the payment (including any extension granted for making such payment), and",
    "the return, claim, statement, or other document, or payment was, within the time prescribed in subparagraph (A), deposited in the mail in the United States in an envelope or other appropriate wrapper, postage prepaid, properly addressed to the agency, officer, or office with which the return, claim, statement, or other document is required to be filed, or to which such payment is required to be made.",
    "This section shall apply in the case of postmarks not made by the United States Postal Service only if and to the extent provided by regulations prescribed by the Secretary.",
    "For purposes of this section, if any return, claim, statement, or other document, or payment, is sent by United States registered mail—",
    "such registration shall be prima facie evidence that the return, claim, statement, or other document was delivered to the agency, officer, or office to which addressed; and",
    "the date of registration shall be deemed the postmark date.",
    "The Secretary is authorized to provide by regulations the extent to which the provisions of paragraph (1) with respect to prima facie evidence of delivery and the postmark date shall apply to certified mail and electronic filing.",
    "This section shall not apply with respect to—",
    "the filing of a document in, or the making of a payment to, any court other than the Tax Court,",
    "currency or other medium of payment unless actually received and accounted for, or",
    "returns, claims, statements, or other documents, or payments, which are required under any provision of the internal revenue laws or the regulations thereunder to be delivered by any method other than by mailing.",
    "If any deposit required to be made (pursuant to regulations prescribed by the Secretary under section 6302(c)) on or before a prescribed date is, after such date, delivered by the United States mail to the bank, trust company, domestic building and loan association, or credit union authorized to receive such deposit, such deposit shall be deemed received by such bank, trust company, domestic building and loan association, or credit union on the date the deposit was mailed.",
    "Paragraph (1) shall apply only if the person required to make the deposit establishes that—",
    "the date of mailing falls on or before the second day before the prescribed date for making the deposit (including any extension of time granted for making such deposit), and",
    "the deposit was, on or before such second day, mailed in the United States in an envelope or other appropriate wrapper, postage prepaid, properly addressed to the bank, trust company, domestic building and loan association, or credit union authorized to receive such deposit.",
    "In applying subsection (c) for purposes of this subsection, the term “payment” includes “deposit”, and the reference to the postmark date refers to the date of mailing.",
    "Paragraph (1) shall not apply with respect to any deposit of $20,000 or more by any person who is required to deposit any tax more than once a month.",
    "Any reference in this section to the United States mail shall be treated as including a reference to any designated delivery service, and any reference in this section to a postmark by the United States Postal Service shall be treated as including a reference to any date recorded or marked as described in paragraph (2)(C) by any designated delivery service.",
    "For purposes of this subsection, the term “designated delivery service” means any delivery service provided by a trade or business if such service is designated by the Secretary for purposes of this section. The Secretary may designate a delivery service under the preceding sentence only if the Secretary determines that such service—",
    "is available to the general public,",
    "is at least as timely and reliable on a regular basis as the United States mail,",
    "records electronically to its data base, kept in the regular course of its business, or marks on the cover in which any item referred to in this section is to be delivered, the date on which such item was given to such trade or business for delivery, and",
    "meets such other criteria as the Secretary may prescribe.",
    "The Secretary may provide a rule similar to the rule of paragraph (1) with respect to any service provided by a designated delivery service which is substantially equivalent to United States registered or certified mail."]
  -- US:7505
  | .personalPropertyResale =>
    ["Any personal property acquired by the United States in payment of or as security for debts arising under the internal revenue laws may be sold by the Secretary in accordance with such regulations as may be prescribed by the Secretary.",
    "In case of the resale of such property, the proceeds of the sale shall be paid into the Treasury as internal revenue collections, and there shall be rendered a distinct account of all charges incurred in such sales."]
  -- US:7506
  | .governmentLand =>
    ["The Secretary shall have charge of all real estate which is or shall become the property of the United States by judgment of forfeiture under the internal revenue laws, or which has been or shall be assigned, set off, or conveyed by purchase or otherwise to the United States in payment of debts or penalties arising under the laws relating to internal revenue, or which has been or shall be vested in the United States by mortgage or other security for the payment of such debts, or which has been redeemed by the United States, and of all trusts created for the use of the United States in payment of such debts due them.",
    "The Secretary, may, at public sale, and upon not less than 20 days’ notice, sell and dispose of any real estate owned or held by the United States as aforesaid.",
    "Until such sale, the Secretary may lease such real estate owned as aforesaid on such terms and for such period as the Secretary shall deem proper.",
    "In cases where real estate has or may become the property of the United States by conveyance or otherwise, in payment of or as security for a debt arising under the laws relating to internal revenue, and such debt shall have been paid, together with the interest thereon, at the rate of 1 percent per month, to the United States, within 2 years from the date of the acquisition of such real estate, it shall be lawful for the Secretary to release by deed or otherwise convey such real estate to the debtor from whom it was taken, or to his heirs or other legal representatives."]
  -- US:7507
  | .bankAbatement =>
    ["Whenever and after any bank or trust company, a substantial portion of the business of which consists of receiving deposits and making loans and discounts, has ceased to do business by reason of insolvency or bankruptcy, no tax shall be assessed or collected, or paid into the Treasury of the United States, on account of such bank or trust company, which shall diminish the assets thereof necessary for the full payment of all its depositors; and such tax shall be abated from such national banks as are found by the Comptroller of the Currency to be insolvent; and the Secretary, when the facts shall appear to him, is authorized to remit so much of the said tax against any such insolvent banks and trust companies organized under State law as shall be found to affect the claims of their depositors.",
    "Whenever any bank or trust company, a substantial portion of the business of which consists of receiving deposits and making loans and discounts, has been released or discharged from its liability to its depositors for any part of their claims against it, and such depositors have accepted, in lieu thereof, a lien upon subsequent earnings of such bank or trust company, or claims against assets segregated by such bank or trust company or against assets transferred from it to an individual or corporate trustee or agent, no tax shall be assessed or collected, or paid into the Treasury of the United States, on account of such bank or trust company, such individual or corporate trustee or such agent, which shall diminish the assets thereof which are available for the payment of such depositor claims and which are necessary for the full payment thereof. The term “agent”, as used in this subsection, shall be deemed to include a corporation acting as a liquidating agent.",
    "Any such tax collected shall be deemed to be erroneously collected, and shall be refunded subject to all provisions and limitations of law, so far as applicable, relating to the refunding of taxes.",
    "Any tax, the assessment, collection, or payment of which is barred under subsection (a), or any such tax which has been abated or remitted shall be assessed or reassessed whenever it shall appear that payment of the tax will not diminish the assets as aforesaid.",
    "Any tax, the assessment, collection, or payment of which is barred under subsection (b), or any such tax which has been refunded shall be assessed or reassessed after full payment of such claims of depositors to the extent of the remaining assets segregated or transferred as described in subsection (b).",
    "The running of the statute of limitations on the making of assessment and collection shall be suspended during, and for 90 days beyond, the period for which, pursuant to this section, assessment or collection may not be made, and a tax may be reassessed as provided in paragraphs (2) and (3) of this subsection and collected, during the time within which, had there been no abatement, collection might have been made.",
    "This section shall not apply to any tax imposed by chapter 21 or chapter 23."]
  -- US:7512
  | .separateTrustDeposit =>
    ["Whenever any person who is required to collect, account for, and pay over any tax imposed by subtitle C or chapter 33—",
    "at the time and in the manner prescribed by law or regulations (A) fails to collect, truthfully account for, or pay over such tax, or (B) fails to make deposits, payments, or returns of such tax, and",
    "is notified, by notice delivered in hand to such person, of any such failure,",
    "then all the requirements of subsection (b) shall be complied with. In the case of a corporation, partnership, or trust, notice delivered in hand to an officer, partner, or trustee, shall, for purposes of this section, be deemed to be notice delivered in hand to such corporation, partnership, or trust and to all officers, partners, trustees, and employees thereof.",
    "Any person who is required to collect, account for, and pay over any tax imposed by subtitle C or chapter 33, if notice has been delivered to such person in accordance with subsection (a), shall collect the taxes imposed by subtitle C or chapter 33 which become collectible after delivery of such notice, shall (not later than the end of the second banking day after any amount of such taxes is collected) deposit such amount in a separate account in a bank (as defined in section 581), and shall keep the amount of such taxes in such account until payment over to the United States. Any such account shall be designated as a special fund in trust for the United States, payable to the United States by such person as trustee.",
    "Whenever the Secretary is satisfied, with respect to any notification made under subsection (a), that all requirements of law and regulations with respect to the taxes imposed by subtitle C or chapter 33, as the case may be, will henceforth be complied with, he may cancel such notification. Such cancellation shall take effect at such time as is specified in the notice of such cancellation."]
  -- US:7513
  | .filmReproduction =>
    ["The Secretary is authorized to have any Federal agency or any person process films or other photoimpressions of any return, document, or other matter, and make reproductions from films or photoimpressions of any return, document, or other matter.",
    "The Secretary shall prescribe regulations which shall provide such safeguards as in the opinion of the Secretary are necessary or appropriate to protect the film, photoimpressions, and reproductions made therefrom, against any unauthorized use, and to protect the information contained therein against any unauthorized disclosure.",
    "For penalty for violation of regulations for safeguarding against unauthorized use of any film or photoimpression, or reproduction made therefrom, and against unauthorized disclosure of information contained therein, see section 7213."]
  -- US:7517
  | .appraisalReply =>
    ["If the Secretary makes a determination or a proposed determination of the value of an item of property for purposes of the tax imposed under chapter 11, 12, or 13, he shall furnish, on the written request of the executor, donor, or the person required to make the return of the tax imposed by chapter 13 (as the case may be), to such executor, donor, or person a written statement containing the material required by subsection (b). Such statement shall be furnished not later than 45 days after the later of the date of such request or the date of such determination or proposed determination.",
    "A statement required to be furnished under subsection (a) with respect to the value of an item of property shall—",
    "explain the basis on which the valuation was determined or proposed,",
    "set forth any computation used in arriving at such value, and",
    "contain a copy of any expert appraisal made by or for the Secretary.",
    "Except to the extent otherwise provided by law, the value determined or proposed by the Secretary with respect to which a statement is furnished under this section, and the method used in arriving at such value, shall not be binding on the Secretary."]
  -- US:7520
  | .remainderFactor =>
    ["For purposes of this title, the value of any annuity, any interest for life or a term of years, or any remainder or reversionary interest shall be determined—",
    "under tables prescribed by the Secretary, and",
    "by using an interest rate (rounded to the nearest 2/10ths of 1 percent) equal to 120 percent of the Federal midterm rate in effect under section 1274(d)(1) for the month in which the valuation date falls.",
    "If an income, estate, or gift tax charitable contribution is allowable for any part of the property transferred, the taxpayer may elect to use such Federal midterm rate for either of the 2 months preceding the month in which the valuation date falls for purposes of paragraph (2). In the case of transfers of more than 1 interest in the same property with respect to which the taxpayer may use the same rate under paragraph (2), the taxpayer shall use the same rate with respect to each such interest.",
    "This section shall not apply for purposes of part I of subchapter D of chapter 1 or any other provision specified in regulations.",
    "The tables prescribed by the Secretary for purposes of subsection (a) shall contain valuation factors for a series of interest rate categories.",
    "The Secretary shall revise the initial tables prescribed for purposes of subsection (a) to take into account the most recent mortality experience available as of the time of such revision. Such tables shall be revised not less frequently than once each 10 years to take into account the most recent mortality experience available as of the time of the revision.",
    "For purposes of this section, the term “valuation date” means the date as of which the valuation is made.",
    "For purposes of this section, the term “tables” includes formulas."]
  -- US:7521
  | .interviewGuarantees =>
    ["Any officer or employee of the Internal Revenue Service in connection with any in-person interview with any taxpayer relating to the determination or collection of any tax shall, upon advance request of such taxpayer, allow the taxpayer to make an audio recording of such interview at the taxpayer’s own expense and with the taxpayer’s own equipment.",
    "An officer or employee of the Internal Revenue Service may record any interview described in paragraph (1) if such officer or employee—",
    "informs the taxpayer of such recording prior to the interview, and",
    "upon request of the taxpayer, provides the taxpayer with a transcript or copy of such recording but only if the taxpayer provides reimbursement for the cost of the transcription and reproduction of such transcript or copy.",
    "An officer or employee of the Internal Revenue Service shall before or at an initial interview provide to the taxpayer—",
    "in the case of an in-person interview with the taxpayer relating to the determination of any tax, an explanation of the audit process and the taxpayer’s rights under such process, or",
    "in the case of an in-person interview with the taxpayer relating to the collection of any tax, an explanation of the collection process and the taxpayer’s rights under such process.",
    "If the taxpayer clearly states to an officer or employee of the Internal Revenue Service at any time during any interview (other than an interview initiated by an administrative summons issued under subchapter A of chapter 78) that the taxpayer wishes to consult with an attorney, certified public accountant, enrolled agent, enrolled actuary, or any other person permitted to represent the taxpayer before the Internal Revenue Service, such officer or employee shall suspend such interview regardless of whether the taxpayer may have answered one or more questions.",
    "Any attorney, certified public accountant, enrolled agent, enrolled actuary, or any other person permitted to represent the taxpayer before the Internal Revenue Service who is not disbarred or suspended from practice before the Internal Revenue Service and who has a written power of attorney executed by the taxpayer may be authorized by such taxpayer to represent the taxpayer in any interview described in subsection (a). An officer or employee of the Internal Revenue Service may not require a taxpayer to accompany the representative in the absence of an administrative summons issued to the taxpayer under subchapter A of chapter 78. Such an officer or employee, with the consent of the immediate supervisor of such officer or employee, may notify the taxpayer directly that such officer or employee believes such representative is responsible for unreasonable delay or hindrance of an Internal Revenue Service examination or investigation of the taxpayer.",
    "This section shall not apply to criminal investigations or investigations relating to the integrity of any officer or employee of the Internal Revenue Service."]
  -- US:7522
  | .noticeDetails =>
    ["Any notice to which this section applies shall describe the basis for, and identify the amounts (if any) of, the tax due, interest, additional amounts, additions to the tax, and assessable penalties included in such notice. An inadequate description under the preceding sentence shall not invalidate such notice.",
    "This section shall apply to—",
    "any tax due notice or deficiency notice described in section 6155, 6212, or 6303,",
    "any notice generated out of any information return matching program, and",
    "the 1st letter of proposed deficiency which allows the taxpayer an opportunity for administrative review in the Internal Revenue Service Independent Office of Appeals."]
  -- US:7525
  | .advisorCommunications =>
    ["With respect to tax advice, the same common law protections of confidentiality which apply to a communication between a taxpayer and an attorney shall also apply to a communication between a taxpayer and any federally authorized tax practitioner to the extent the communication would be considered a privileged communication if it were between a taxpayer and an attorney.",
    "Paragraph (1) may only be asserted in—",
    "any noncriminal tax matter before the Internal Revenue Service; and",
    "any noncriminal tax proceeding in Federal court brought by or against the United States.",
    "For purposes of this subsection—",
    "The term “federally authorized tax practitioner” means any individual who is authorized under Federal law to practice before the Internal Revenue Service if such practice is subject to Federal regulation under section 330 of title 31 , United States Code.",
    "The term “tax advice” means advice given by an individual with respect to a matter which is within the scope of the individual’s authority to practice described in subparagraph (A).",
    "The privilege under subsection (a) shall not apply to any written communication which is—",
    "between a federally authorized tax practitioner and—",
    "any person,",
    "any director, officer, employee, agent, or representative of the person, or",
    "any other person holding a capital or profits interest in the person, and",
    "in connection with the promotion of the direct or indirect participation of the person in any tax shelter (as defined in section 6662(d)(2)(C)(ii))."]
  -- US:7518
  | .qualifiedShipFunds =>
    ["The amount deposited in a fund established under chapter 535 of title 46 of the United States Code (hereinafter in this section referred to as a “capital construction fund”) shall not exceed for any taxable year the sum of:",
    "that portion of the taxable income of the owner or lessee for such year (computed as provided in chapter 1 but without regard to the carryback of any net operating loss or net capital loss and without regard to this section) which is attributable to the operation of the agreement vessels in the foreign or domestic commerce of the United States or in the fisheries of the United States,",
    "the amount allowable as a deduction under section 167 for such year with respect to the agreement vessels,",
    "if the transaction is not taken into account for purposes of subparagraph (A), the net proceeds (as defined in joint regulations) from—",
    "the sale or other disposition of any agreement vessel, or",
    "insurance or indemnity attributable to any agreement vessel, and",
    "the receipts from the investment or reinvestment of amounts held in such fund.",
    "In the case of a lessee, the maximum amount which may be deposited with respect to an agreement vessel by reason of paragraph (1)(B) for any period shall be reduced by any amount which, under an agreement entered into under chapter 535 of title 46, United States Code, the owner is required or permitted to deposit for such period with respect to such vessel by reason of paragraph (1)(B).",
    "For purposes of paragraph (1), the term “agreement vessel” includes barges and containers which are part of the complement of such vessel and which are provided for in the agreement.",
    "Amounts in any capital construction fund shall be kept in the depository or depositories specified in the agreement and shall be subject to such trustee and other fiduciary requirements as may be specified by the Secretary.",
    "Amounts in any capital construction fund may be invested only in interest-bearing securities approved by the Secretary; except that, if such Secretary consents thereto, an agreed percentage (not in excess of 60 percent) of the assets of the fund may be invested in the stock of domestic corporations. Such stock must be currently fully listed and registered on an exchange registered with the Securities and Exchange Commission as a national securities exchange, and must be stock which would be acquired by prudent men of discretion and intelligence in such matters who are seeking a reasonable income and the preservation of their capital. If at any time the fair market value of the stock in the fund is more than the agreed percentage of the assets in the fund, any subsequent investment of amounts deposited in the fund, and any subsequent withdrawal from the fund, shall be made in such a way as to tend to restore the fund to a situation in which the fair market value of the stock does not exceed such agreed percentage.",
    "For purposes of this subsection, if the common stock of a corporation meets the requirements of this subsection and if the preferred stock of such corporation would meet such requirements but for the fact that it cannot be listed and registered as required because it is nonvoting stock, such preferred stock shall be treated as meeting the requirements of this subsection.",
    "For purposes of this title—",
    "taxable income (determined without regard to this section and chapter 535 of title 46, United States Code) for the taxable year shall be reduced by an amount equal to the amount deposited for the taxable year out of amounts referred to in subsection (a)(1)(A),",
    "gain from a transaction referred to in subsection (a)(1)(C) shall not be taken into account if an amount equal to the net proceeds (as defined in joint regulations) from such transaction is deposited in the fund,",
    "the earnings (including gains and losses) from the investment and reinvestment of amounts held in the fund shall not be taken into account,",
    "the earnings and profits (within the meaning of section 316) of any corporation shall be determined without regard to this section and chapter 535 of title 46, United States Code, and",
    "in applying the tax imposed by section 531 (relating to the accumulated earnings tax), amounts while held in the fund shall not be taken into account.",
    "Paragraph (1) shall apply with respect to any amount only if such amount is deposited in the fund pursuant to the agreement and not later than the time provided in joint regulations.",
    "For purposes of this section—",
    "Within a capital construction fund 3 accounts shall be maintained:",
    "the capital account,",
    "the capital gain account, and",
    "the ordinary income account.",
    "The capital account shall consist of—",
    "amounts referred to in subsection (a)(1)(B),",
    "amounts referred to in subsection (a)(1)(C) other than that portion thereof which represents gain not taken into account by reason of subsection (c)(1)(B),",
    "the percentage applicable under section 243(a)(1) of any dividend received by the fund with respect to which the person maintaining the fund would (but for subsection (c)(1)(C)) be allowed a deduction under section 243, and",
    "interest income exempt from taxation under section 103.",
    "The capital gain account shall consist of—",
    "amounts representing capital gains on assets held for more than 6 months and referred to in subsection (a)(1)(C) or (a)(1)(D), reduced by",
    "amounts representing capital losses on assets held in the fund for more than 6 months.",
    "The ordinary income account shall consist of—",
    "amounts referred to in subsection (a)(1)(A),",
    "amounts representing capital gains on assets held for 6 months or less and referred to in subsection (a)(1)(C) or (a)(1)(D), reduced by",
    "amounts representing capital losses on assets held in the fund for 6 months or less,",
    "interest (not including any tax-exempt interest referred to in paragraph (2)(D)) and other ordinary income (not including any dividend referred to in subparagraph (E)) received on assets held in the fund,",
    "ordinary income from a transaction described in subsection (a)(1)(C), and",
    "the portion of any dividend referred to in paragraph (2)(C) not taken into account under such paragraph.",
    "Except on termination of a capital construction fund, capital losses referred to in paragraph (3)(B) or in paragraph (4)(B)(ii) shall be allowed only as an offset to gains referred to in paragraph (3)(A) or (4)(B)(i), respectively.",
    "A qualified withdrawal from the fund is one made in accordance with the terms of the agreement but only if it is for:",
    "the acquisition, construction, or reconstruction of a qualified vessel,",
    "the acquisition, construction, or reconstruction of barges and containers which are part of the complement of a qualified vessel, or",
    "the payment of the principal on indebtedness incurred in connection with the acquisition, construction, or reconstruction of a qualified vessel or a barge or container which is part of the complement of a qualified vessel.",
    "Except to the extent provided in regulations prescribed by the Secretary, subparagraph (B), and so much of subparagraph (C) as relates only to barges and containers, shall apply only with respect to barges and containers constructed in the United States.",
    "Under joint regulations, if the Secretary determines that any substantial obligation under any agreement is not being fulfilled, he may, after notice and opportunity for hearing to the person maintaining the fund, treat the entire fund or any portion thereof as an amount withdrawn from the fund in a nonqualified withdrawal.",
    "Any qualified withdrawal from a fund shall be treated—",
    "first as made out of the capital account,",
    "second as made out of the capital gain account, and",
    "third as made out of the ordinary income account.",
    "If any portion of a qualified withdrawal for a vessel, barge, or container is made out of the ordinary income account, the basis of such vessel, barge, or container shall be reduced by an amount equal to such portion.",
    "If any portion of a qualified withdrawal for a vessel, barge, or container is made out of the capital gain account, the basis of such vessel, barge, or container shall be reduced by an amount equal to such portion.",
    "If any portion of a qualified withdrawal to pay the principal on any indebtedness is made out of the ordinary income account or the capital gain account, then an amount equal to the aggregate reduction which would be required by paragraphs (2) and (3) if this were a qualified withdrawal for a purpose described in such paragraphs shall be applied, in the order provided in joint regulations, to reduce the basis of vessels, barges, and containers owned by the person maintaining the fund. Any amount of a withdrawal remaining after the application of the preceding sentence shall be treated as a nonqualified withdrawal.",
    "If any property the basis of which was reduced under paragraph (2), (3), or (4) is disposed of, any gain realized on such disposition, to the extent it does not exceed the aggregate reduction in the basis of such property under such paragraphs, shall be treated as an amount referred to in subsection (g)(3)(A) which was withdrawn on the date of such disposition. Subject to such conditions and requirements as may be provided in joint regulations, the preceding sentence shall not apply to a disposition where there is a redeposit in an amount determined under joint regulations which will, insofar as practicable, restore the fund to the position it was in before the withdrawal.",
    "Except as provided in subsection (h), any withdrawal from a capital construction fund which is not a qualified withdrawal shall be treated as a nonqualified withdrawal.",
    "Any nonqualified withdrawal from a fund shall be treated—",
    "first as made out of the ordinary income account,",
    "second as made out of the capital gain account, and",
    "third as made out of the capital account.",
    "For purposes of this section, items withdrawn from any account shall be treated as withdrawn on a first-in-first-out basis; except that (i) any nonqualified withdrawal for research, development, and design expenses incident to new and advanced ship design, machinery and equipment, and (ii) any amount treated as a nonqualified withdrawal under the second sentence of subsection (f)(4), shall be treated as withdrawn on a last-in-first-out basis.",
    "For purposes of this title—",
    "any amount referred to in paragraph (2)(A) shall be included in income as an item of ordinary income for the taxable year in which the withdrawal is made,",
    "any amount referred to in paragraph (2)(B) shall be included in income for the taxable year in which the withdrawal is made as an item of gain realized during such year from the disposition of an asset held for more than 6 months, and",
    "for the period on or before the last date prescribed for payment of tax for the taxable year in which this withdrawal is made—",
    "no interest shall be payable under section 6601 and no addition to the tax shall be payable under section 6651,",
    "interest on the amount of the additional tax attributable to any item referred to in subparagraph (A) or (B) shall be paid at the applicable rate (as defined in paragraph (4)) from the last date prescribed for payment of the tax for the taxable year for which such item was deposited in the fund, and",
    "no interest shall be payable on amounts referred to in clauses (i) and (ii) of paragraph (2) or in the case of any nonqualified withdrawal arising from the application of the recapture provision of section 606(5) of the Merchant Marine Act, 1936, as in effect on December 31, 1969 .",
    "For purposes of paragraph (3)(C)(ii), the applicable rate of interest for any nonqualified withdrawal shall be determined and published jointly by the Secretary of the Treasury or his delegate and the applicable Secretary and shall bear a relationship to 8 percent which the Secretaries determine under joint regulations to be comparable to the relationship which the money rates and investment yields for the calendar year immediately preceding the beginning of the taxable year bear to the money rates and investment yields for the calendar year 1970.",
    "The applicable percentage of any amount which remains in a capital construction fund at the close of the 26th, 27th, 28th, 29th, or 30th taxable year following the taxable year for which such amount was deposited shall be treated as a nonqualified withdrawal in accordance with the following table: If the amount remains in the fund at the close of the— The applicable percentage is— 26th taxable year 20 percent 27th taxable year 40 percent 28th taxable year 60 percent 29th taxable year 80 percent 30th taxable year 100 percent.",
    "The earnings of any capital construction fund for any taxable year (other than net gains) shall be treated for purposes of this paragraph as an amount deposited for such taxable year.",
    "For purposes of subparagraph (A), an amount shall not be treated as remaining in a capital construction fund at the close of any taxable year to the extent there is a binding contract at the close of such year for a qualified withdrawal of such amount with respect to an identified item for which such withdrawal may be made.",
    "If the Secretary determines that the balance in any capital construction fund exceeds the amount which is appropriate to meet the vessel construction program objectives of the person who established such fund, the amount of such excess shall be treated as a nonqualified withdrawal under subparagraph (A) unless such person develops appropriate program objectives within 3 years to dissipate such excess.",
    "For purposes of this paragraph, all amounts in a capital construction fund on January 1, 1987 , shall be treated as deposited in such fund on such date.",
    "In the case of any taxable year for which there is a nonqualified withdrawal (including any amount so treated under paragraph (5)), the tax imposed by chapter 1 shall be determined—",
    "by excluding such withdrawal from gross income, and",
    "by increasing the tax imposed by chapter 1 by the product of the amount of such withdrawal and the highest rate of tax specified in section 1 (section 11 in the case of a corporation).",
    "In the case of a taxpayer other than a corporation, with respect to the portion of any nonqualified withdrawal made out of the capital gain account during a taxable year to which section 1(h) applies, the rate of tax taken into account under the preceding sentence shall not exceed 20 percent.",
    "If any portion of a nonqualified withdrawal is properly attributable to deposits (other than earnings on deposits) made by the taxpayer in any taxable year which did not reduce the taxpayer’s liability for tax under chapter 1 for any taxable year preceding the taxable year in which such withdrawal occurs—",
    "such portion shall not be taken into account under subparagraph (A), and",
    "an amount equal to such portion shall be treated as allowed as a deduction under section 172 for the taxable year in which such withdrawal occurs.",
    "Any nonqualified withdrawal excluded from gross income under subparagraph (A) shall be excluded in determining taxable income under section 172(b)(2).",
    "Under joint regulations—",
    "a transfer of a fund from one person to another person in a transaction to which section 381 applies may be treated as if such transaction did not constitute a nonqualified withdrawal, and",
    "a similar rule shall be applied in the case of a continuation of a partnership.",
    "For purposes of this section, any term defined in chapter 535 of title 46, United States Code, which is also used in this section (including the definition of “Secretary”) shall have the meaning given such term by such chapter as in effect on the date of the enactment of this section."]
  -- US:7519
  | .section444Deposit =>
    ["This section applies to a partnership or S corporation for any taxable year, if—",
    "an election under section 444 is in effect for the taxable year, and",
    "the required payment determined under subsection (b) for such taxable year (or any preceding taxable year) exceeds $500.",
    "For purposes of this section, the term “required payment” means, with respect to any applicable election year of a partnership or S corporation, an amount equal to—",
    "the excess of the product of—",
    "the applicable percentage of the adjusted highest section 1 rate, multiplied by",
    "the net base year income of the entity, over",
    "the net required payment balance.",
    "For purposes of paragraph (1)(A), the term “adjusted highest section 1 rate” means the highest rate of tax in effect under section 1 as of the end of the base year plus 1 percentage point (or, in the case of applicable election years beginning in 1987, 36 percent).",
    "If, for any applicable election year, the amount determined under subsection (b)(2) exceeds the amount determined under subsection (b)(1), the entity shall be entitled to a refund of such excess for such year.",
    "If—",
    "an election under section 444 is terminated effective with respect to any year, or",
    "the entity is liquidated during any year, the entity shall be entitled to a refund of the net required payment balance.",
    "Any refund under this subsection shall be payable on the later of—",
    "April 15 of the calendar year following—",
    "in the case of the year referred to in paragraph (1), the calendar year in which it begins,",
    "in the case of the year referred to in paragraph (2), the calendar year in which it ends, or",
    "the day 90 days after the day on which claim therefor is filed with the Secretary.",
    "For purposes of this section—",
    "An entity’s net base year income shall be equal to the sum of—",
    "the deferral ratio multiplied by the entity’s net income for the base year, plus",
    "the excess (if any) of—",
    "the deferral ratio multiplied by the aggregate amount of applicable payments made by the entity during the base year, over",
    "the aggregate amount of such applicable payments made during the deferral period of the base year.",
    "For purposes of this paragraph, the term “deferral ratio” means the ratio which the number of months in the deferral period of the base year bears to the number of months in the partnership’s or S corporation’s taxable year.",
    "Net income is determined by taking into account the aggregate amount of the following items—",
    "In the case of a partnership, net income shall be the amount (not below zero) determined by taking into account the aggregate amount of the partnership’s items described in section 702(a) (other than credits and tax-exempt income).",
    "In the case of an S corporation, net income shall be the amount (not below zero) determined by taking into account the aggregate amount of the S corporation’s items described in section 1366(a) (other than credits and tax-exempt income). If the S corporation was a C corporation for the base year, its taxable income for such year shall be treated as its net income for such year (and such corporation shall be treated as an S corporation for such taxable year for purposes of paragraph (3)).",
    "For purposes of subparagraph (A) or (B), any limitation on the amount of any item described in either such paragraph which may be taken into account for purposes of computing the taxable income of a partner or shareholder shall be disregarded.",
    "The term “applicable payment” means amounts paid by a partnership or S corporation which are includible in gross income of a partner or shareholder.",
    "The term “applicable payment” shall not include any—",
    "gain from the sale or exchange of property between the partner or shareholder and the partnership or S corporation, and",
    "dividend paid by the S corporation.",
    "The applicable percentage is the percentage determined in accordance with the following table: If the applicable election year of the partnership or S corporation begins during: The applicable percentage is: 1987 25 1988 50 1989 75 1990 or thereafter 100. Notwithstanding the preceding provisions of this paragraph, the applicable percentage for any partnership or S corporation shall be 100 percent unless more than 50 percent of such entity’s net income for the short taxable year which would have resulted if the entity had not made an election under section 444 would have been allocated to partners or shareholders who would have been entitled to the benefits of section 806(e)(2)(C) of the Tax Reform Act of 1986 with respect to such income.",
    "Any guaranteed payment by a partnership shall not be treated as an applicable payment, and the amount of the net income of the partnership shall be determined by not taking such guaranteed payment into account.",
    "For purposes of subparagraph (A), the term “guaranteed payment” means any payment referred to in section 707(c).",
    "For purposes of this section—",
    "The term “deferral period” has the meaning given to such term by section 444(b)(4).",
    "The term “base year” means, with respect to any applicable election year, the taxable year of the partnership or S corporation preceding such applicable election year.",
    "The term “applicable election year” means any taxable year of a partnership or S corporation with respect to which an election is in effect under section 444.",
    "Each partnership or S corporation which makes an election under section 444 shall include on any required return or statement such information as the Secretary shall prescribe as is necessary to carry out the provisions of this section.",
    "The term “net required payment balance” means the excess (if any) of—",
    "the aggregate of the required payments under this section for all preceding applicable election years, over",
    "the aggregate amount allowable as a refund to the entity under subsection (c) for all preceding applicable election years.",
    "Except as otherwise provided in this subsection or in regulations prescribed by the Secretary, any payment required by this section shall be assessed and collected in the same manner as if it were a tax imposed by subtitle C.",
    "The amount of any payment required by this section shall be paid on or before April 15 of the calendar year following the calendar year in which the applicable election year begins (or such later date as may be prescribed by the Secretary).",
    "For purposes of determining interest, any payment required by this section shall be treated as a tax; except that no interest shall be allowed with respect to any refund of a payment made under this section.",
    "In the case of any failure by any person to pay on the date prescribed therefor any amount required by this section, there shall be imposed on such person a penalty of 10 percent of the underpayment. For purposes of the preceding sentence, the term “underpayment” means the excess of the amount of the payment required under this section over the amount (if any) of such payment paid on or before the date prescribed therefor. No penalty shall be imposed under this subparagraph on any failure which is shown to be due to reasonable cause and not willful neglect.",
    "For purposes of part II of subchapter A of chapter 68, any payment required by this section shall be treated as a tax.",
    "If any partnership or S corporation willfully fails to comply with the requirements of this section, section 444 shall cease to apply with respect to such partnership or S corporation.",
    "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the provisions of this section and section 280H, including regulations providing for appropriate adjustments in the application of this section and sections 280H and 444 in cases where—",
    "2 or more applicable election years begin in the same calendar year, or",
    "the base year is a taxable year of less than 12 months."]
  -- US:7523
  | .federalBudgetGraphs =>
    ["In the case of any booklet of instructions for Form 1040, 1040A, or 1040EZ prepared by the Secretary for filing individual income tax returns for taxable years beginning in any calendar year, the Secretary shall include in a prominent place—",
    "a pie-shaped graph showing the relative sizes of the major outlay categories, and",
    "a pie-shaped graph showing the relative sizes of the major income categories.",
    "For purposes of subsection (a)—",
    "The term “major outlay categories” means the following:",
    "Defense, veterans, and foreign affairs.",
    "Social security, medicare, and other retirement.",
    "Physical, human, and community development.",
    "Social programs.",
    "Law enforcement and general government.",
    "Interest on the debt.",
    "The term “major income categories” means the following:",
    "Social security, medicare, and unemployment and other retirement taxes.",
    "Personal income taxes.",
    "Corporate income taxes.",
    "Borrowing to cover the deficit.",
    "Excise, customs, estate, gift, and miscellaneous taxes.",
    "The pie-shaped graph showing the major outlay categories shall include the following footnotes:",
    "A footnote to the category referred to in paragraph (1)(A) showing the percentage of the total outlays which is for defense, the percentage of total outlays which is for veterans, and the percentage of total outlays which is for foreign affairs.",
    "A footnote to the category referred to in paragraph (1)(C) showing that such category consists of agriculture, natural resources, environment, transportation, education, job training, economic development, space, energy, and general science.",
    "A footnote to the category referred to in paragraph (1)(D) showing the percentage of the total outlays which is for medicaid, supplemental nutrition assistance program benefits, and assistance under a State program funded under part A of title IV of the Social Security Act and the percentage of total outlays which is for public health, unemployment, assisted housing, and social services.",
    "The graphs required under subsection (a) shall be based on data for the most recent fiscal year for which complete data is available as of the completion of the preparation of the instructions by the Secretary."]
  -- US:7526
  | .clinicGrants =>
    ["The Secretary may, subject to the availability of appropriated funds, make grants to provide matching funds for the development, expansion, or continuation of qualified low-income taxpayer clinics.",
    "For purposes of this section—",
    "The term “qualified low-income taxpayer clinic” means a clinic that—",
    "does not charge more than a nominal fee for its services (except for reimbursement of actual costs incurred); and",
    "represents low-income taxpayers in controversies with the Internal Revenue Service; or",
    "operates programs to inform individuals for whom English is a second language about their rights and responsibilities under this title.",
    "A clinic meets the requirements of subparagraph (A)(ii)(I) if—",
    "at least 90 percent of the taxpayers represented by the clinic have incomes which do not exceed 250 percent of the poverty level, as determined in accordance with criteria established by the Director of the Office of Management and Budget; and",
    "the amount in controversy for any taxable year generally does not exceed the amount specified in section 7463.",
    "The term “clinic” includes—",
    "a clinical program at an accredited law, business, or accounting school in which students represent low-income taxpayers in controversies arising under this title; and",
    "an organization described in section 501(c) and exempt from tax under section 501(a) which satisfies the requirements of paragraph (1) through representation of taxpayers or referral of taxpayers to qualified representatives.",
    "The term “qualified representative” means any individual (whether or not an attorney) who is authorized to practice before the Internal Revenue Service or the applicable court.",
    "Unless otherwise provided by specific appropriation, the Secretary shall not allocate more than $6,000,000 per year (exclusive of costs of administering the program) to grants under this section.",
    "The aggregate amount of grants which may be made under this section to a clinic for a year shall not exceed $100,000.",
    "Upon application of a qualified low-income taxpayer clinic, the Secretary is authorized to award a multi-year grant not to exceed 3 years.",
    "In determining whether to make a grant under this section, the Secretary shall consider—",
    "the numbers of taxpayers who will be served by the clinic, including the number of taxpayers in the geographical area for whom English is a second language;",
    "the existence of other low-income taxpayer clinics serving the same population;",
    "the quality of the program offered by the low-income taxpayer clinic, including the qualifications of its administrators and qualified representatives, and its record, if any, in providing service to low-income taxpayers; and",
    "alternative funding sources available to the clinic, including amounts received from other grants and contributions, and the endowment and resources of the institution sponsoring the clinic.",
    "A low-income taxpayer clinic must provide matching funds on a dollar-for-dollar basis for all grants provided under this section. Matching funds may include—",
    "the salary (including fringe benefits) of individuals performing services for the clinic; and",
    "the cost of equipment used in the clinic.",
    "Indirect expenses, including general overhead of the institution sponsoring the clinic, shall not be counted as matching funds.",
    "Notwithstanding any other provision of law, officers and employees of the Department of the Treasury may—",
    "advise taxpayers of the availability of, and eligibility requirements for receiving, advice and assistance from one or more specific qualified low-income taxpayer clinics receiving funding under this section, and",
    "provide information regarding the location of, and contact information for, such clinics."]
  -- US:7528
  | .serviceFees =>
    ["The Secretary shall establish a program requiring the payment of user fees for—",
    "requests to the Internal Revenue Service for ruling letters, opinion letters, and determination letters, and",
    "other similar requests.",
    "The fees charged under the program required by subsection (a)—",
    "shall vary according to categories (or subcategories) established by the Secretary,",
    "shall be determined after taking into account the average time for (and difficulty of) complying with requests in each category (and subcategory), and",
    "shall be payable in advance.",
    "The Secretary shall provide for such exemptions (and reduced fees) under such program as the Secretary determines to be appropriate.",
    "The Secretary shall not require payment of user fees under such program for requests for determination letters with respect to the qualified status of a pension benefit plan maintained solely by 1 or more eligible employers or any trust which is part of the plan. The preceding sentence shall not apply to any request—",
    "made after the later of—",
    "the fifth plan year the pension benefit plan is in existence, or",
    "the end of any remedial amendment period with respect to the plan beginning within the first 5 plan years, or",
    "made by the sponsor of any prototype or similar plan which the sponsor intends to market to participating employers.",
    "For purposes of subparagraph (B)—",
    "The term “pension benefit plan” means a pension, profit-sharing, stock bonus, annuity, or employee stock ownership plan.",
    "The term “eligible employer” means an eligible employer (as defined in section 408(p)(2)(C)(i)(I)) which has at least 1 employee who is not a highly compensated employee (as defined in section 414(q)) and is participating in the plan. The determination of whether an employer is an eligible employer under subparagraph (B) shall be made as of the date of the request described in such subparagraph.",
    "For purposes of any determination of average fees charged, any request to which subparagraph (B) applies shall not be taken into account.",
    "The average fee charged under the program required by subsection (a) shall not be less than the amount determined under the following table: Average Category Fee Employee plan ruling and opinion $250 Exempt organization ruling $350 Employee plan determination $300 Exempt organization determination $275 Chief counsel ruling $200.",
    "The fee charged under the program in connection with the certification by the Secretary of a professional employer organization under section 7705 shall be an annual fee not to exceed $1,000 per year."]
  -- US:7529
  | .identityNotices =>
    ["If the Secretary determines that there has been or may have been an unauthorized use of the identity of any individual, the Secretary shall, without jeopardizing an investigation relating to tax administration—",
    "as soon as practicable—",
    "notify the individual of such determination,",
    "provide instructions on how to file a report with law enforcement regarding the unauthorized use,",
    "identify any steps to be taken by the individual to permit law enforcement to access personal information of the individual during the investigation,",
    "provide information regarding actions the individual may take in order to protect the individual from harm relating to the unauthorized use, and",
    "offer identity protection measures to the individual, such as the use of an identity protection personal identification number, and",
    "at the time the information described in paragraph (1) is provided (or, if not available at such time, as soon as practicable thereafter), issue additional notifications to such individual (or such individual’s designee) regarding—",
    "whether an investigation has been initiated in regards to such unauthorized use,",
    "whether the investigation substantiated an unauthorized use of the identity of the individual, and",
    "whether—",
    "any action has been taken against a person relating to such unauthorized use, or",
    "any referral has been made for criminal prosecution of such person and, to the extent such information is available, whether such person has been criminally charged by indictment or information.",
    "For purposes of this section, the unauthorized use of the identity of an individual includes the unauthorized use of the identity of the individual to obtain employment.",
    "For purposes of this section, in making a determination as to whether there has been or may have been an unauthorized use of the identity of an individual to obtain employment, the Secretary shall review any information—",
    "obtained from a statement described in section 6051 or an information return relating to compensation for services rendered other than as an employee, or",
    "provided to the Internal Revenue Service by the Social Security Administration regarding any statement described in section 6051,",
    "which indicates that the social security account number provided on such statement or information return does not correspond with the name provided on such statement or information return or the name on the tax return reporting the income which is included on such statement or information return."]
  -- US:7526A
  | .volunteerGrants =>
    ["The Secretary shall establish a Community Volunteer Income Tax Assistance Matching Grant Program under which the Secretary may, subject to the availability of appropriated funds, make grants to provide matching funds for the development, expansion, or continuation of qualified return preparation programs assisting applicable taxpayers and members of underserved populations.",
    "Qualified return preparation programs may use grants received under this section for—",
    "ordinary and necessary costs associated with program operation in accordance with cost principles under the applicable Office of Management and Budget circular, including—",
    "wages or salaries of persons coordinating the activities of the program,",
    "developing training materials, conducting training, and performing quality reviews of the returns prepared under the program,",
    "equipment purchases, and",
    "vehicle-related expenses associated with remote or rural tax preparation services,",
    "outreach and educational activities described in subsection (c)(2)(B), and",
    "services related to financial education and capability, asset development, and the establishment of savings accounts in connection with tax return preparation.",
    "A qualified return preparation program must provide matching funds on a dollar-for-dollar basis for all grants provided under this section. Matching funds may include—",
    "the salary (including fringe benefits) of individuals performing services for the program,",
    "the cost of equipment used in the program, and",
    "other ordinary and necessary costs associated with the program.",
    "Indirect expenses, including general overhead of any entity administering the program, shall not be counted as matching funds.",
    "Each applicant for a grant under this section shall submit an application to the Secretary at such time, in such manner, and containing such information as the Secretary may reasonably require.",
    "In awarding grants under this section, the Secretary shall give priority to applications which demonstrate—",
    "assistance to applicable taxpayers, with emphasis on outreach to, and services for, such taxpayers,",
    "taxpayer outreach and educational activities relating to eligibility and availability of income supports available through this title, including the earned income tax credit, and",
    "specific outreach and focus on one or more underserved populations.",
    "In determining matching grants under this section, the Secretary shall only take into account amounts provided by the qualified return preparation program for expenses described in subsection (b).",
    "The Secretary shall establish procedures for, and shall conduct not less frequently than once every 5 calendar years during which a qualified return preparation program is operating under a grant under this section, periodic site visits—",
    "to ensure the program is carrying out the purposes of this section, and",
    "to determine whether the program meets such program adherence standards as the Secretary shall by regulation or other guidance prescribe.",
    "In the case of any qualified return preparation program which—",
    "is awarded a grant under this section, and",
    "is subsequently determined—",
    "not to meet the program adherence standards described in paragraph (1)(B), or",
    "not to be otherwise carrying out the purposes of this section,",
    "such program shall not be eligible for any additional grants under this section unless such program provides sufficient documentation of corrective measures established to address any such deficiencies determined.",
    "For purposes of this section—",
    "The term “qualified return preparation program” means any program—",
    "which provides assistance to individuals, not less than 90 percent of whom are applicable taxpayers, in preparing and filing Federal income tax returns,",
    "which is administered by a qualified entity,",
    "in which all volunteers who assist in the preparation of Federal income tax returns meet the training requirements prescribed by the Secretary, and",
    "which uses a quality review process which reviews 100 percent of all returns.",
    "The term “qualified entity” means any entity which—",
    "is an eligible organization,",
    "is in compliance with Federal tax filing and payment requirements,",
    "is not debarred or suspended from Federal contracts, grants, or cooperative agreements, and",
    "agrees to provide documentation to substantiate any matching funds provided pursuant to the grant program under this section.",
    "The term “eligible organization” means—",
    "an institution of higher education which is described in section 102 (other than subsection (a)(1)(C) thereof) of the Higher Education Act of 1965 ( 20 U.S.C. 1002 ), as in effect on the date of the enactment of this section, and which has not been disqualified from participating in a program under title IV of such Act,",
    "an organization described in section 501(c) and exempt from tax under section 501(a),",
    "a local government agency, including—",
    "a county or municipal government agency, and",
    "an Indian tribe, as defined in section 4(13) of the Native American Housing Assistance and Self-Determination Act of 1996 ( 25 U.S.C. 4103(13) ), including any tribally designated housing entity (as defined in section 4(22) of such Act ( 25 U.S.C. 4103(22) )), tribal subsidiary, subdivision, or other wholly owned tribal entity,",
    "a local, State, regional, or national coalition (with one lead organization which meets the eligibility requirements of clause (i), (ii), or (iii) acting as the applicant organization), or",
    "in the case of applicable taxpayers and members of underserved populations with respect to which no organizations described in the preceding clauses are available—",
    "a State government agency, or",
    "an office providing Cooperative Extension services (as established at the land-grant colleges and universities under the Smith-Lever Act of May 8, 1914 ).",
    "The term “applicable taxpayer” means a taxpayer whose income for the taxable year does not exceed an amount equal to the completed phaseout amount under section 32(b) for a married couple filing a joint return with three or more qualifying children, as determined in a revenue procedure or other published guidance.",
    "The term “underserved population” includes populations of persons with disabilities, persons with limited English proficiency, Native Americans, individuals living in rural areas, members of the Armed Forces and their spouses, and the elderly.",
    "Upon application of a qualified return preparation program, the Secretary is authorized to award a multi-year grant not to exceed 3 years.",
    "Unless otherwise provided by specific appropriation, the Secretary shall not allocate more than $30 million per fiscal year (exclusive of costs of administering the program) to grants under this section.",
    "The Secretary shall promote tax preparation through qualified return preparation programs through the use of mass communications and other means.",
    "The Secretary may provide taxpayers information regarding qualified return preparation programs receiving grants under this section.",
    "Qualified return preparation programs receiving a grant under this section are encouraged, in appropriate cases, to—",
    "advise taxpayers of the availability of, and eligibility requirements for receiving, advice and assistance from qualified low-income taxpayer clinics receiving funding under section 7526, and",
    "provide information regarding the location of, and contact information for, such clinics."]
end TaxLaw.BusinessCreditsRelatedTimeLimitsLaw
