import TaxLaw.TextReading
import TaxLaw.ReviewedCalifornia

namespace TaxLaw.ReviewedTexts
open TextReading
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

/-- The independently retrieved references, names and definitions below
    are tied to the whole ordered text of their exact versions. Use
    TextReading.effect_iff and TextReading.branches at a named proof. -/
theorem us7806Authority :
    StatutoryCases.«US:7806».paragraphs.head?.map StatutoryCheck.Paragraph.text =
      some "The cross references in this title to other portions of the title, or other provisions of law, where the word “see” is used, are made only for convenience, and shall be given no legal effect." ∧
    StatutoryCases.«US:7806».rule.run .seeWithinTitle = .ordinary .referenceOnly ∧
    StatutoryCases.«US:7806».rule.run .seeOtherLaw = .ordinary .referenceOnly ∧
    StatutoryCases.«US:7806».rule.run .lawBeingReferenced = .outside :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ca16Modals :
    StatutoryCases.«CA:16@RTC16.1939154».paragraphs.map StatutoryCheck.Paragraph.text =
      ["“Shall” is mandatory and “may” is permissive."] := rfl

theorem ca105 : Confirms StatutoryCases.«CA:105@RTC105.2020584»
    ⟨"CA:105@RTC105.2020584", "5d3eafb319841896262a9b057fd94a38e4de00710c0ea15d109c293b24eb5efb"⟩
    ⟨["(a) Except as provided in Section 83.5, “improvements” includes both of the following:", "(1) All buildings, structures, fixtures, and fences erected on or affixed to the land.", "(2) All fruit, nut-bearing, or ornamental trees and vines, not of natural growth, and not exempt from taxation, except date palms under eight years of age.", "(b) This section shall go into effect on the date Chapter 4.5 (commencing with Section 83) goes into effect pursuant to subdivision (a) of Section 88."], fun _ => none⟩ :=
  ⟨rfl, by decide +kernel, by intro x; rfl⟩

theorem ca106 : Confirms StatutoryCases.«CA:106@RTC106.2020586»
    ⟨"CA:106@RTC106.2020586", "1351b450b11742af15b56cab0dba05737f68957361d1ad6648481c3f20feceec"⟩
    ⟨["(a) Except as provided in Section 83.5, “personal property” includes all property except real estate.", "(b) This section shall go into effect on the date Chapter 4.5 (commencing with Section 83) of Part 0.5 goes into effect pursuant to subdivision (a) of Section 88."], fun _ => none⟩ :=
  ⟨rfl, by decide +kernel, by intro x; rfl⟩

theorem ca10701 : Confirms StatutoryCases.«CA:10701@RTC10701.194140»
    ⟨"CA:10701@RTC10701.194140", "12a8f08bfcd89801e456d6fa19e8f4e995516b7e1bf5e5a9a8377a2f57fd82e7"⟩
    (naming "This part" "RTC, Division 2, Part 5" .knownMayCite
      true "Vehicle License Fee Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca11201 : Confirms StatutoryCases.«CA:11201@RTC11201.19781209»
    ⟨"CA:11201@RTC11201.19781209", "765f3c5c6f98117cbfd00e88b0e34df83a265b92229eecb8904b1b4ca5dc34f1"⟩
    (naming "This part" "RTC, Division 2, Part 6" .knownMayCite
      true "Private Railroad Car Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca11901 : Confirms StatutoryCases.«CA:11901@RTC11901.196817»
    ⟨"CA:11901@RTC11901.196817", "3f66fe42c331cd4c7c7984de4e9f80bee873a13164b8c06cec8170e723b7b260"⟩
    (naming "This act" "RTC §11901 (this act)" .knownMayCite
      true "Documentary Transfer Tax Act" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca13201 : Confirms StatutoryCases.«CA:13201@RTC13201.199311423»
    ⟨"CA:13201@RTC13201.199311423", "888762e973b2cb436b5e84163939187575be587f5130b53b20957b2e591a3038"⟩
    (naming "This part" "RTC, Division 2, Part 7.5" .shallBeKnownMayCite
      true "Nonadmitted Insurance Tax Law" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca13303 : Confirms StatutoryCases.«CA:13303@RTC13303.1982»
    ⟨"CA:13303@RTC13303.1982", "a31ce6ecc2dcbd4dbbd5936dcf84adf8f70e5aa169df8049bfa30ec51325d374"⟩
    ⟨["The Legislature shall provide for the collection and administration of the tax imposed by Section 13302."],
      fun x => some (TaxLaw.ReviewedCalifornia.predict13303 x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.ReviewedCalifornia.reviewed13303⟩

theorem ca13810_3 : Confirms StatutoryCases.«CA:13810.3@RTC13810.3.1982153515»
    ⟨"CA:13810.3@RTC13810.3.1982153515", "e94a67e68044135b9d9132d632a19e689a385c11468e20373b1a994460610a95"⟩
    (naming "This article" "RTC, Division 2, Part 8, Chapter 7, Article 6" .mayCite
      true "Uniform Act on Interstate Compromise of Death Taxes" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca13820_12 : Confirms StatutoryCases.«CA:13820.12@RTC13820.12.1982153515»
    ⟨"CA:13820.12@RTC13820.12.1982153515", "9df4f2bf281fe43cb14812d3d184b09c151a60fc500281fe83b7399b3093e473"⟩
    (naming "This article" "RTC, Division 2, Part 8, Chapter 7, Article 7" .mayCite
      true "Uniform Act on Interstate Arbitration of Death Taxes" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca16700 : Confirms StatutoryCases.«CA:16700@RTC16700.19771079»
    ⟨"CA:16700@RTC16700.19771079", "737a6be3131688d26453236b09ec3199712e880a6380204956d9e5741316a77c"⟩
    (naming "This part" "RTC, Division 2, Part 9.5" .known
      true "Generation Skipping Transfer Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca17001 : Confirms StatutoryCases.«CA:17001@RTC17001.1955939»
    ⟨"CA:17001@RTC17001.1955939", "cefee0a9962ad5acbc4476a78afafbcfa83e5829e7c4d116e15f75347e1eb8dd"⟩
    (naming "This part" "RTC, Division 2, Part 10" .knownMayCite
      true "Personal Income Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca19850 : Confirms StatutoryCases.«CA:19850@RTC19850.20076061»
    ⟨"CA:19850@RTC19850.20076061", "fca5dff7378045710f006ec8e1d379268a37ea0bd57657243026dc42314c02b6"⟩
    (naming "This act" "RTC §19850 (this act)" .shallBeKnownMayCite
      true "Earned Income Tax Credit Information Act" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca1 : Confirms StatutoryCases.«CA:1@RTC1.1939154»
    ⟨"CA:1@RTC1.1939154", "2f488aefbba7a5de2d6f017d93f75d2af2613da18aa51eebc2f014b9ea9db2c2"⟩
    (naming "This act" "RTC §1 (this act)" .shallBeKnown
      true "Revenue and Taxation Code" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca20501 : Confirms StatutoryCases.«CA:20501@RTC20501.197843»
    ⟨"CA:20501@RTC20501.197843", "c6c46a1c2eddee19692c485af5b13a36bcdbbdee3ee0ad1549a7ed5e9ca5acb9"⟩
    (naming "This chapter" "RTC, Division 2, Part 10.5, Chapter 1" .shallBeKnownMayCite
      true "Gonsalves-Deukmejian-Petris Senior Citizens Property Tax Assistance Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca20581 : Confirms StatutoryCases.«CA:20581@RTC20581.198415782»
    ⟨"CA:20581@RTC20581.198415782", "0d30e9af7bb3d74744bbaa23a3731b9169fb2dbf036fe7071056ff2570e83c62"⟩
    (naming "This chapter" "RTC, Division 2, Part 10.5, Chapter 2" .shallBeKnownMayCite
      true "Senior Citizens and Disabled Citizens Property Tax Postponement Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca20625 : Confirms StatutoryCases.«CA:20625@RTC20625.197843»
    ⟨"CA:20625@RTC20625.197843", "2d4246d3a2997e0a3c0a14989cdf34f9eab1acf66fb18fd71a9b5e4d0bbaca84"⟩
    (naming "This chapter" "RTC, Division 2, Part 10.5, Chapter 3" .shallBeKnownMayCite
      true "Senior Citizens Tenant-Stockholder Property Tax Postponement Law" .outsideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca20639 : Confirms StatutoryCases.«CA:20639@RTC20639.201889615»
    ⟨"CA:20639@RTC20639.201889615", "7de660916841ba53e1f90d971305cd1ca6e4c2159743ce448ad5af0d5e335ae7"⟩
    (naming "This chapter" "RTC, Division 2, Part 10.5, Chapter 3.3" .shallBeKnownMayCite
      true "Senior Citizens Manufactured Home Property Tax Postponement Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca20640 : Confirms StatutoryCases.«CA:20640@RTC20640.1978576»
    ⟨"CA:20640@RTC20640.1978576", "7f1114bce4937e4e14052dd2da576abbd31cb7417b8e7bce36956d0bf611e65a"⟩
    (naming "This chapter" "RTC, Division 2, Part 10.5, Chapter 3.5" .shallBeKnownMayCite
      true "Senior Citizens Possessory Interest Holder Property Tax Postponement Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca20800 : Confirms StatutoryCases.«CA:20800@RTC20800.20113693»
    ⟨"CA:20800@RTC20800.20113693", "6010acfbedf5757a83d3845832efb4652496da6c41dead6d6c105edf823d1133"⟩
    (naming "This part" "RTC, Division 2, Part 10.6" .shallBeKnownMayCite
      true "County Deferred Property Tax Program for Senior Citizens and Disabled Citizens" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca21001 : Confirms StatutoryCases.«CA:21001@RTC21001.198815732»
    ⟨"CA:21001@RTC21001.198815732", "6748d9c3ffbc33f1966ca39fa645ca85ebb8d4af5819af67835fe9b2fa4eb905"⟩
    (naming "This part" "RTC, Division 2, Part 10.7" .shallBeKnownMayCite
      true "Katz-Harris Taxpayers’ Bill of Rights Act" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca23001 : Confirms StatutoryCases.«CA:23001@RTC23001.200154322»
    ⟨"CA:23001@RTC23001.200154322", "988257976e40a1ae17a070ae1e0e5fd33b2cd5c7bb221b637b3a48c386e45249"⟩
    (naming "This part" "RTC, Division 2, Part 11" .knownMayCite
      true "Corporation Tax Law" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca25139 : Confirms StatutoryCases.«CA:25139@RTC25139.19662»
    ⟨"CA:25139@RTC25139.19662", "167f7e299be6b91de3db4097488f84aae513cacdc17655609c95c53d1e832249"⟩
    (naming "Sections 25120 to 25139, inclusive," "RTC §§25120–25139" .mayCite
      true "Uniform Division of Income for Tax Purposes Act" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca30001 : Confirms StatutoryCases.«CA:30001@RTC30001.19896341»
    ⟨"CA:30001@RTC30001.19896341", "7b9e0683ae53870619a637bc8e0346779d121ca390915c61d69d0eb1340b55fc"⟩
    (naming "This part" "RTC, Division 2, Part 13" .knownMayCite
      true "Cigarette and Tobacco Products Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca31201 : Confirms StatutoryCases.«CA:31201@RTC31201.20175052»
    ⟨"CA:31201@RTC31201.20175052", "8655c569ad772ee31fa8a7158c7e9e6e78332b4403007425f3bbf3dbbf450791"⟩
    (naming "This part" "RTC, Division 2, Part 13.7" .shallBeKnownMayCite
      true "Property Tax Reimbursement Law" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca32001 : Confirms StatutoryCases.«CA:32001@RTC32001.19551842»
    ⟨"CA:32001@RTC32001.19551842", "45d955ac155718ffd3df17eca24167be7673cbb1db2e1104df706e557ac308e3"⟩
    (naming "This part" "RTC, Division 2, Part 14" .knownMayCite
      true "Alcoholic Beverage Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca38101 : Confirms StatutoryCases.«CA:38101@RTC38101.1976176»
    ⟨"CA:38101@RTC38101.1976176", "1588a8c6c39578aeea777f98369b6dc4d750abf6fad1dd5b5c2fc13b66dceff0"⟩
    (naming "This part" "RTC, Division 2, Part 18.5" .knownMayCite
      true "Timber Yield Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca40001 : Confirms StatutoryCases.«CA:40001@RTC40001.1974991»
    ⟨"CA:40001@RTC40001.1974991", "49ce8bbe08d664a2d39a1d574076bdcebf4399bc5b2745059ea5b7415673453c"⟩
    (naming "This part" "RTC, Division 2, Part 19" .knownMayCite
      true "Energy Resources Surcharge Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca41001 : Confirms StatutoryCases.«CA:41001@RTC41001.1976443»
    ⟨"CA:41001@RTC41001.1976443", "2e99a6e3cebd6dee9f30e7d5b30fdd10adae48f0a9675c72eac6896390d7bc70"⟩
    (naming "This part" "RTC, Division 2, Part 20" .knownMayCite
      true "Emergency Telephone Users Surcharge Act" .outsideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca43001 : Confirms StatutoryCases.«CA:43001@RTC43001.19817563»
    ⟨"CA:43001@RTC43001.19817563", "db0ff3c13e7086d659af16655da26e6b9f1ec0b43e36b2142842db989b668f17"⟩
    (naming "This part" "RTC, Division 2, Part 22" .shallBeKnownMayCite
      true "Hazardous Substances Tax Law" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca43800 : Confirms StatutoryCases.«CA:43800@RTC43800.199412239»
    ⟨"CA:43800@RTC43800.199412239", "033b0393208e239c873f0a1249a7ce46d1feaff7b0986aabf77683795e167ae5"⟩
    (naming "This part" "RTC, Division 2, Part 22.1" .shallBeKnownMayCiteCommas
      true "Hazardous Spill Prevention Fee Law" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca44000 : Confirms StatutoryCases.«CA:44000@RTC44000.200349128»
    ⟨"CA:44000@RTC44000.200349128", "a28eb19322d9e91657ddea3eccded9fe89a72fd76e767cbfab78b2fee9f622a7"⟩
    (naming "This part" "RTC, Division 2, Part 22.5" .shallBeKnownMayCiteCommas
      true "Marine Invasive Species Fee Collection Law" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca45001 : Confirms StatutoryCases.«CA:45001@RTC45001.199365642»
    ⟨"CA:45001@RTC45001.199365642", "be79e6b2a0e8d02e52a08d856c91ebe0e9660d66ee7d303fdc29564d3f137758"⟩
    (naming "This part" "RTC, Division 2, Part 23" .shallBeKnownMayCiteCommas
      true "Integrated Waste Management Fee Law" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca46001 : Confirms StatutoryCases.«CA:46001@RTC46001.19913006»
    ⟨"CA:46001@RTC46001.19913006", "59965d3c29e71523daae6d0e7401d9f82f651392f13503be00d19bf6ced5ff5d"⟩
    (naming "This part" "RTC, Division 2, Part 24" .shallBeKnownMayCite
      true "Oil Spill Response, Prevention, and Administration Fees Law" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca50101 : Confirms StatutoryCases.«CA:50101@RTC50101.198914426»
    ⟨"CA:50101@RTC50101.198914426", "681b4dd68976aba5d72d3a746273f1ccd70284e90bba3ef813712bd8f741c0e0"⟩
    (naming "This part" "RTC, Division 2, Part 26" .shallBeKnownMayCite
      true "Underground Storage Tank Maintenance Fee Law" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca55001 : Confirms StatutoryCases.«CA:55001@RTC55001.20131772»
    ⟨"CA:55001@RTC55001.20131772", "9d57a370c1603094ec0513b4875a8129c23420cb1b56663737375ff9ccf5eedb"⟩
    (naming "This part" "RTC, Division 2, Part 30" .shallBeKnownMayCite
      true "Fee Collection Procedures Law" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca5800 : Confirms StatutoryCases.«CA:5800@RTC5800.19917962»
    ⟨"CA:5800@RTC5800.19917962", "6239562bbed2836b4948907103e673c4b8ef3d03a9269c75823bdb9beefccd87"⟩
    (naming "This part" "RTC, Division 1, Part 13" .shallBeKnownMayCite
      false "The Manufactured Home Property Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca5900 : Confirms StatutoryCases.«CA:5900@RTC5900.199338710»
    ⟨"CA:5900@RTC5900.199338710", "00ae55a507ad28a767c5e8c7ad139233dc74cbf9f7bdaafe00d3caefe5415bd7"⟩
    (naming "This part" "RTC, Division 1, Part 14" .shallBeKnownMayCite
      false "The Morgan Property Taxpayers’ Bill of Rights" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca60001 : Confirms StatutoryCases.«CA:60001@RTC60001.199491217»
    ⟨"CA:60001@RTC60001.199491217", "a8f930c09c044e1fe367feb03bfba9f290ce063a429cc1ae86e2c16c03ddff02"⟩
    (naming "This part" "RTC, Division 2, Part 31" .knownMayCite
      true "Diesel Fuel Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca6001 : Confirms StatutoryCases.«CA:6001@RTC6001.194136»
    ⟨"CA:6001@RTC6001.194136", "48790468a7b11a6ddc0e8efe5e78f46b73c5dc930527741d4fd4370165c389dc"⟩
    (naming "This part" "RTC, Division 2, Part 1" .knownMayCite
      true "Sales and Use Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca6005 : Confirms StatutoryCases.«CA:6005@RTC6005.1994120046»
    ⟨"CA:6005@RTC6005.1994120046", "7621651416feb8032d6fb07b22e77c86309bddbf55351185245a91f374123ff1"⟩
    ⟨["“Person” includes any individual, firm, partnership, joint venture, limited liability company, association, social club, fraternal organization, corporation, estate, trust, business trust, receiver, assignee for the benefit of creditors, trustee, trustee in bankruptcy, syndicate, the United States, this state, any county, city and county, municipality, district, or other political subdivision of the state, or any other group or combination acting as a unit."],
      fun x => some (TaxLaw.ReviewedCalifornia.predict6005 x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.ReviewedCalifornia.reviewed6005⟩

theorem ca6013 : Confirms StatutoryCases.«CA:6013@RTC6013.194136»
    ⟨"CA:6013@RTC6013.194136", "86348087a6638183ebbdd6d23136a3a7acc5c038479f7f9e2c33ee95d21458ef"⟩
    ⟨["“Business” includes any activity engaged in by any person or caused to be engaged in by him with the object of gain, benefit, or advantage, either direct or indirect."],
      fun x => some (TaxLaw.ReviewedCalifornia.predict6013 x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.ReviewedCalifornia.reviewed6013⟩

theorem ca6016 : Confirms StatutoryCases.«CA:6016@RTC6016.194136»
    ⟨"CA:6016@RTC6016.194136", "6b425f75b287272fc08bea08b81e6d105169707e9af687c4c3f0cd8201d6accb"⟩
    ⟨["“Tangible personal property” means personal property which may be seen, weighed, measured, felt, or touched, or which is in any other manner perceptible to the senses."],
      fun x => some (TaxLaw.ReviewedCalifornia.predict6016 x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.ReviewedCalifornia.reviewed6016⟩

theorem ca6017 : Confirms StatutoryCases.«CA:6017@RTC6017.194136»
    ⟨"CA:6017@RTC6017.194136", "6acc50172060da75e148db8ec76060c7614bbdb8c146c767fd345c09db7a367c"⟩
    ⟨["“In this State” or “in the State” means within the exterior limits of the State of California and includes all territory within these limits owned by or ceded to the United States of America."],
      fun x => some (TaxLaw.ReviewedCalifornia.predict6017 x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.ReviewedCalifornia.reviewed6017⟩

theorem ca6025 : Confirms StatutoryCases.«CA:6025@RTC6025.20037021»
    ⟨"CA:6025@RTC6025.20037021", "dbef96b74fe7ddca835d75ee7cd0b096ed044f52c6703341242443dffa095d46"⟩
    (naming "This chapter" "RTC, Division 2, Part 1, Chapter 1.5" .shallRefer
      true "Streamlined Sales Tax Project" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca6040 : Confirms StatutoryCases.«CA:6040@RTC6040.201952»
    ⟨"CA:6040@RTC6040.201952", "577e91826d5eccf0868cbd18e1283c6e0b0ac4fed7e88b53ddf282304384118a"⟩
    (naming "This chapter" "RTC, Division 2, Part 1, Chapter 1.7" .shallRefer
      true "Marketplace Facilitator Act" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca7080 : Confirms StatutoryCases.«CA:7080@RTC7080.198815741»
    ⟨"CA:7080@RTC7080.198815741", "36103167941bde36dd0075b515538e5a9a8a158dcb060bac9c148126e5298aac"⟩
    (naming "This article" "RTC, Division 2, Part 1, Chapter 8, Article 3" .shallBeKnownMayCite
      false "The Harris-Katz California Taxpayers’ Bill of Rights" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca7200 : Confirms StatutoryCases.«CA:7200@RTC7200.19551311»
    ⟨"CA:7200@RTC7200.19551311", "2acbfe66e90c167e3d1f9da9a88256b05e2cb3ea87782e277aa833a3adb3c3e5"⟩
    (naming "This part" "RTC, Division 2, Part 1.5" .knownMayCite
      true "Bradley-Burns Uniform Local Sales and Use Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca7221 : Confirms StatutoryCases.«CA:7221@RTC7221.19977024»
    ⟨"CA:7221@RTC7221.19977024", "a91d8d2e500ba406ea750bd6363dad175d295f23e5e5596d35ad800708f7d519"⟩
    (naming "This chapter" "RTC, Division 2, Part 1.5, Chapter 2" .shallBeKnownMayCite
      true "Bradley-Burns Bill of Rights" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca7251 : Confirms StatutoryCases.«CA:7251@RTC7251.196924»
    ⟨"CA:7251@RTC7251.196924", "97f17cb34b6675ef7a84b9e73603632dbf3904ef21b439c1c2572f29265d15a6"⟩
    (naming "This part" "RTC, Division 2, Part 1.6" .knownMayCite
      true "Transactions and Use Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca7284_8 : Confirms StatutoryCases.«CA:7284.8@RTC7284.8.2018611»
    ⟨"CA:7284.8@RTC7284.8.2018611", "82d06fd2c068a928a70343d524e8d57662f8f4107aafaeb1ef9bd88e282c3aa2"⟩
    (naming "This chapter" "RTC, Division 2, Part 1.7, Chapter 1.8" .shallBeKnownMayCite
      true "Keep Groceries Affordable Act of 2018" .unquoted) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca7301 : Confirms StatutoryCases.«CA:7301@RTC7301.200010532»
    ⟨"CA:7301@RTC7301.200010532", "69761b5123d0f825457db75cf63ebed5ee93beb899be680a345485585df813ed"⟩
    (naming "This part" "RTC, Division 2, Part 2" .knownMayCite
      true "Motor Vehicle Fuel Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem ca8601 : Confirms StatutoryCases.«CA:8601@RTC8601.194138»
    ⟨"CA:8601@RTC8601.194138", "e81190e0af3d77cf2c7fb9e0137983c4185c2452935c4829546914a6f965b0c9"⟩
    (naming "This part" "RTC, Division 2, Part 3" .knownMayCite
      true "Use Fuel Tax Law" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

def us1023Routes : List (String × String) := [
  ("certain distributions by a corporation which are applied in reduction of basis of stock,", "section 301(c)(2)"),
  ("basis in case of construction of new vessels,", "chapter 533 of title 46, United States Code")]

theorem us1023 : Confirms StatutoryCases.«US:1023»
    ⟨"US:1023", "088eabdbe73e1c340ea876d30af9a80677d5bec9ede323f69e2100dee4572919"⟩
    (references us1023Routes) :=
  ⟨rfl, by decide +kernel, read_references us1023Routes⟩

def us1063Routes : List (String × String) := [
  ("nonrecognition of gain in connection with the transfer of obsolete vessels to the Maritime Administration under chapter 573 of title 46, United States Code,", "section 57307 of title 46 "),
  ("recognition of gain or loss in connection with the construction of new vessels,", "chapter 533 of title 46, United States Code")]

theorem us1063 : Confirms StatutoryCases.«US:1063»
    ⟨"US:1063", "f3fb546a7a44de23033774c0ffd77875fdf5cf454a82c8e5084c93c4faafa7e6"⟩
    (references us1063Routes) :=
  ⟨rfl, by decide +kernel, read_references us1063Routes⟩

def us12Routes : List (String × String) := [
  ("tax on the unrelated business income of certain charitable and other corporations exempt from tax under this chapter,", "section 511"),
  ("accumulated earnings tax and personal holding company tax,", "parts I and II of subchapter G (sec. 531 and following)"),
  ("doubling of tax on corporations of certain foreign countries,", "section 891"),
  ("rate of withholding in case of foreign corporations,", "section 1442"),
  ("alternative minimum tax,", "section 55")]

theorem us12 : Confirms StatutoryCases.«US:12»
    ⟨"US:12", "b15709763c1dcf357ded2d286963f30c2f6f16f9703ecb39008c627a24ea4531"⟩
    (references us12Routes) :=
  ⟨rfl, by decide +kernel, read_references us12Routes⟩

def us1505Routes : List (String × String) := [
  ("suspension of running of statute of limitations when notice in respect of a deficiency is mailed to one corporation,", "section 6503(a)(1)"),
  ("allocation of income and deductions of related trades or businesses,", "section 482")]

theorem us1505 : Confirms StatutoryCases.«US:1505»
    ⟨"US:1505", "170114f10cf99aed9928e53aad99a1de8dc166b496eff5660b6ef389bfd9e041"⟩
    (references us1505Routes) :=
  ⟨rfl, by decide +kernel, read_references us1505Routes⟩

def us153Routes : List (String × String) := [
  ("deductions of estates and trusts, in lieu of the exemptions under section 151,", "section 642(b)"),
  ("exemptions of nonresident aliens,", "section 873(b)(3)"),
  ("determination of marital status,", "section 7703")]

theorem us153 : Confirms StatutoryCases.«US:153»
    ⟨"US:153", "d3a2840ba62060ec6d37d4d05504519bbeebc58735f360e5892f95a572379d24"⟩
    (references us153Routes) :=
  ⟨rfl, by decide +kernel, read_references us153Routes⟩

def us2046Routes : List (String × String) := [
  ("provisions relating to the effect of a qualified disclaimer for purposes of this chapter,", "section 2518")]

theorem us2046 : Confirms StatutoryCases.«US:2046»
    ⟨"US:2046", "53fbd08836adce8ef90e9024213808a11465eb3e20bf844572ee6e724d675cf9"⟩
    (references us2046Routes) :=
  ⟨rfl, by decide +kernel, read_references us2046Routes⟩

def us226Routes : List (String × String) := [
  ("deductions in respect of a decedent,", "section 691")]

theorem us226 : Confirms StatutoryCases.«US:226»
    ⟨"US:226", "fc81c7b39eaa4911eb4e94345d4b7b0542ea345f78872f12687ac56e899e2231"⟩
    (references us226Routes) :=
  ⟨rfl, by decide +kernel, read_references us226Routes⟩

theorem us3128 : Confirms StatutoryCases.«US:3128»
    ⟨"US:3128", "e3154822e5009a6249b465282fd456e8743b5ed9d392cff67c291039922cb45d"⟩
    (naming "This chapter" "Title 26, Chapter 21" .mayCite
      true "Federal Insurance Contributions Act" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem us3233 : Confirms StatutoryCases.«US:3233»
    ⟨"US:3233", "0ffda237b125039cfeb15e077d5bd35ea74582fe55ae622ff9c27d28d5737858"⟩
    (naming "This chapter" "Title 26, Chapter 22" .mayCite
      true "Railroad Retirement Tax Act" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem us3311 : Confirms StatutoryCases.«US:3311»
    ⟨"US:3311", "69f93299e45b9319385dce0568a2b586cedd3d0fc631d457d736394b8d617e19"⟩
    (naming "This chapter" "Title 26, Chapter 23" .mayCite
      true "Federal Unemployment Tax Act" .insideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

def us37Routes : List (String × String) := [
  ("credit against the tax imposed by this subtitle for overpayments of tax,", "section 6401")]

theorem us37 : Confirms StatutoryCases.«US:37»
    ⟨"US:37", "d6f9f7ac3af067f76bc70e04bafc2d900889bbd08e67accc2fa005bc7a29dc8d"⟩
    (references us37Routes) :=
  ⟨rfl, by decide +kernel, read_references us37Routes⟩

def us4084Routes : List (String × String) := [
  ("provisions to relieve farmers from excise tax in the case of gasoline used on the farm for farming purposes,", "section 6420"),
  ("provisions to relieve purchasers of gasoline from excise tax in the case of gasoline used for certain nonhighway purposes, used by local transit systems, or sold for certain exempt purposes,", "section 6421"),
  ("provisions to relieve purchasers from excise tax in the case of taxable fuel not used for taxable purposes,", "section 6427")]

theorem us4084 : Confirms StatutoryCases.«US:4084»
    ⟨"US:4084", "1f309fbad46425adf351caf81f2ed1dc7a6c8c443b3efb7a8fc378b3f2f32dda"⟩
    (references us4084Routes) :=
  ⟨rfl, by decide +kernel, read_references us4084Routes⟩

def us4227Routes : List (String × String) := [
  ("exception for a sale to an Indian tribal government (or its subdivision) for the exclusive use of an Indian tribal government (or its subdivision),", "section 7871")]

theorem us4227 : Confirms StatutoryCases.«US:4227»
    ⟨"US:4227", "7a88528b42ddfe1c7e5688c0d0e5e19723ecfb0e1c54afad01b89de04384b1b1"⟩
    (references us4227Routes) :=
  ⟨rfl, by decide +kernel, read_references us4227Routes⟩

def us4405Routes : List (String × String) := [
  ("penalties and other administrative provisions applicable to this subchapter,", "sections 4421 to 4423, inclusive; and subtitle F")]

theorem us4405 : Confirms StatutoryCases.«US:4405»
    ⟨"US:4405", "68cc7b257e697b0d949e878035888c6fb97e78f7e531e5b00a13be04f7626359"⟩
    (references us4405Routes) :=
  ⟨rfl, by decide +kernel, read_references us4405Routes⟩

def us4414Routes : List (String × String) := [
  ("penalties and other general and administrative provisions applicable to this subchapter,", "sections 4421 to 4423, inclusive; and subtitle F")]

theorem us4414 : Confirms StatutoryCases.«US:4414»
    ⟨"US:4414", "acfd797bf16e0904b1a5e4b3fd0d316e83245b0a9eb9714f7c5c01b7f979c0d2"⟩
    (references us4414Routes) :=
  ⟨rfl, by decide +kernel, read_references us4414Routes⟩

def us4484Routes : List (String × String) := [
  ("penalties and administrative provisions applicable to this subchapter,", "subtitle F"),
  ("exemption for uses by Indian tribal governments (or their subdivisions),", "section 7871")]

theorem us4484 : Confirms StatutoryCases.«US:4484»
    ⟨"US:4484", "2a071cd400e0097422abe831487d072ca02349510f380fc7733dafde95850153"⟩
    (references us4484Routes) :=
  ⟨rfl, by decide +kernel, read_references us4484Routes⟩

def us5Routes : List (String × String) := [
  ("rates of tax on nonresident aliens,", "section 871"),
  ("doubling of tax on citizens of certain foreign countries,", "section 891"),
  ("rate of withholding in the case of nonresident aliens,", "section 1441"),
  ("alternative minimum tax,", "section 55"),
  ("limitation on tax in case of income of members of Armed Forces, astronauts, and victims of certain terrorist attacks on death,", "section 692"),
  ("computation of tax where taxpayer restores substantial amount held under claim of right,", "section 1341")]

theorem us5 : Confirms StatutoryCases.«US:5»
    ⟨"US:5", "c5c7ee2a445b872f313819087b28116dd88142df27f4dbde0dc7bbbd2fb41aad"⟩
    (references us5Routes) :=
  ⟨rfl, by decide +kernel, read_references us5Routes⟩

def us5003Routes : List (String × String) := [
  ("provisions authorizing the withdrawal of distilled spirits free of tax for use by Federal or State agencies,", "sections 5214(a)(2) and 5313"),
  ("provisions authorizing the withdrawal of distilled spirits free of tax by nonprofit educational organizations, scientific universities or colleges of learning, laboratories, hospitals, blood banks, sanitariums, and charitable clinics,", "section 5214(a)(3)"),
  ("provisions authorizing the withdrawal of certain imported distilled spirits from customs custody without payment of tax,", "section 5232"),
  ("provisions authorizing the withdrawal of denatured distilled spirits free of tax,", "section 5214(a)(1)"),
  ("provisions exempting from tax distilled spirits for use in production of vinegar by the vaporizing process,", "section 5505(j)"),
  ("provisions relating to the withdrawal of wine spirits without payment of tax for use in the production of wine,", "section 5373"),
  ("provisions exempting from tax volatile fruit-flavor concentrates,", "section 5511"),
  ("provisions authorizing the withdrawal of distilled spirits from bonded premises without payment of tax for export,", "section 5214(a)(4)"),
  ("provisions authorizing withdrawal of distilled spirits without payment of tax to customs bonded warehouses for export,", "section 5214(a)(9)"),
  ("provisions relating to withdrawal of distilled spirits without payment of tax as supplies for certain vessels and aircraft,", "19 U.S.C. 1309 "),
  ("provisions authorizing regulations for withdrawal of distilled spirits for use of United States free of tax,", "section 7510"),
  ("provisions relating to withdrawal of distilled spirits without payment of tax to foreign-trade zones,", "19 U.S.C. 81c "),
  ("provisions relating to exemption from tax of taxable articles going into the possessions of the United States,", "section 7653(b)"),
  ("provisions authorizing the withdrawal of distilled spirits without payment of tax for use in certain research, development, or testing,", "section 5214(a)(10)"),
  ("provisions authorizing the withdrawal of distilled spirits without payment of tax for transfer to manufacturing bonded warehouses for manufacturing for export,", "section 5214(a)(6)"),
  ("provisions authorizing the withdrawal of articles from the bonded premises of a distilled spirits plant free of tax when contained in an article,", "section 5214(a)(11)"),
  ("provisions relating to allowance for certain losses in bond,", "section 5008(a)")]

theorem us5003 : Confirms StatutoryCases.«US:5003»
    ⟨"US:5003", "a7d6d4cb1ecec86283680a08938c81dd42c5bd8a482695a878eddd5bd3444904"⟩
    (references us5003Routes) :=
  ⟨rfl, by decide +kernel, read_references us5003Routes⟩

def us5068Routes : List (String × String) := [
  ("general administrative provisions applicable to the assessment, collection, refund, etc., of taxes,", "subtitle F")]

theorem us5068 : Confirms StatutoryCases.«US:5068»
    ⟨"US:5068", "784f585781e988ae5b88555e6fdf42146881a0daa85ede13be26800fb3c1944d"⟩
    (references us5068Routes) :=
  ⟨rfl, by decide +kernel, read_references us5068Routes⟩

def us5216Routes : List (String × String) := [
  ("general provisions relating to operations on bonded premises", "part I of this subchapter")]

theorem us5216 : Confirms StatutoryCases.«US:5216»
    ⟨"US:5216", "73b8bff6471a231b9d5e556511592d776979764362fe3086dd71415d6310030f"⟩
    (references us5216Routes) :=
  ⟨rfl, by decide +kernel, read_references us5216Routes⟩

def us5244Routes : List (String × String) := [
  ("provisions authorizing the withdrawal from the bonded premises of a distilled spirits plant of denatured distilled spirits,", "section 5214(a)(1)"),
  ("provisions requiring a permit to procure specially denatured distilled spirits,", "section 5271")]

theorem us5244 : Confirms StatutoryCases.«US:5244»
    ⟨"US:5244", "6224a86136ac6446162153bd3b30ca156a81cd4669b78c424e27398c17ae8ab8"⟩
    (references us5244Routes) :=
  ⟨rfl, by decide +kernel, read_references us5244Routes⟩

def us5403Routes : List (String × String) := [
  ("authority of Secretary to disapprove brewers’ bonds,", "section 5551"),
  ("authority of Secretary to require the installation and use of meters, tanks, and other apparatus,", "section 5552"),
  ("deposit of United States bonds or notes in lieu of sureties,", "section 9303 of title 31 , United States Code")]

theorem us5403 : Confirms StatutoryCases.«US:5403»
    ⟨"US:5403", "b7943d0b771bceff5daa71ae3a533318fe3a02bc22f4114e7f6c5b0d0b2075ad"⟩
    (references us5403Routes) :=
  ⟨rfl, by decide +kernel, read_references us5403Routes⟩

def us5512Routes : List (String × String) := [
  ("applicability of all provisions of this chapter pertaining to distilled spirits and wines, including those requiring payment of tax, to volatile fruit-flavor concentrates sold, transported, or used in violation of law or regulations,", "section 5001(a)(6)")]

theorem us5512 : Confirms StatutoryCases.«US:5512»
    ⟨"US:5512", "1765b5d7a23e0954f17932048550f1862e22b45b6373b5a8cbc1f531482f41ed"⟩
    (references us5512Routes) :=
  ⟨rfl, by decide +kernel, read_references us5512Routes⟩

def us5558Routes : List (String × String) := [
  ("provisions relating to the authority of internal revenue enforcement officers,", "section 7608")]

theorem us5558 : Confirms StatutoryCases.«US:5558»
    ⟨"US:5558", "ec5971edd2b30e870c30985683648b6f11071f3ae70a298f982e677ae206624f"⟩
    (references us5558Routes) :=
  ⟨rfl, by decide +kernel, read_references us5558Routes⟩

def us5663Routes : List (String × String) := [
  ("penalties of common application pertaining to liquors, including wines,", "part IV")]

theorem us5663 : Confirms StatutoryCases.«US:5663»
    ⟨"US:5663", "e9684b89ba81e9af41c4d36df3050d9e3f831ae267ca33666b6825117e97c046"⟩
    (references us5663Routes) :=
  ⟨rfl, by decide +kernel, read_references us5663Routes⟩

def us6117Routes : List (String × String) := [
  ("inspection of records, returns, etc., concerning gasoline or lubricating oils,", "section 4102")]

theorem us6117 : Confirms StatutoryCases.«US:6117»
    ⟨"US:6117", "626fc61258ffe764a3387661b88daaada77a16947965c745019ebe443dec634f"⟩
    (references us6117Routes) :=
  ⟨rfl, by decide +kernel, read_references us6117Routes⟩

def us6207Routes : List (String × String) := [
  ("prohibition of suits to restrain assessment of any tax,", "section 7421"),
  ("prohibition of assessment of taxes against insolvent banks,", "section 7507"),
  ("assessment where property subject to tax has been sold in a distraint proceeding without the tax having been assessed prior to such sale,", "section 6342"),
  ("assessment with respect to taxes required to be paid by chapter 52,", "section 5703"),
  ("assessment in case of distilled spirits removed from place where distilled and not deposited in bonded warehouse,", "section 5006(c)"),
  ("period of limitation upon assessment,", "chapter 66")]

theorem us6207 : Confirms StatutoryCases.«US:6207»
    ⟨"US:6207", "09c47f34d8bc732d656db956de59f6ae253828945a75da97e71eec45040cc05a"⟩
    (references us6207Routes) :=
  ⟨rfl, by decide +kernel, read_references us6207Routes⟩

def us6216Routes : List (String × String) := [
  ("procedures relating to receivership proceedings,", "subchapter B of chapter 70"),
  ("procedures relating to jeopardy assessments,", "subchapter A of chapter 70"),
  ("procedures relating to claims against transferees and fiduciaries,", "chapter 71"),
  ("procedures relating to partnership items,", "subchapter C")]

theorem us6216 : Confirms StatutoryCases.«US:6216»
    ⟨"US:6216", "ae2a7fff0f291647f4707293a2414e8729433bc5bf14b2865d06f6bcb18de95e"⟩
    (references us6216Routes) :=
  ⟨rfl, by decide +kernel, read_references us6216Routes⟩

def us6327Routes : List (String × String) := [
  ("lien in case of tax on distilled spirits,", "section 5004"),
  ("exclusion of tax liability from discharge in cases under title 11 of the United States Code,", "section 523 of such title 11"),
  ("recognition of tax liens in cases under title 11 of the United States Code,", "sections 545 and 724 of such title 11"),
  ("collection of taxes in connection with plans for individuals with regular income in cases under title 11 of the United States Code,", "section 1328 of such title 11"),
  ("provisions permitting the United States to be made party defendant in a proceeding in a State court for the foreclosure of a lien upon real estate where the United States may have a claim upon the premises involved,", "section 2410 of Title 28 of the United States Code"),
  ("priority of lien of the United States in case of insolvency,", "section 3713(a) of title 31 , United States Code")]

theorem us6327 : Confirms StatutoryCases.«US:6327»
    ⟨"US:6327", "14301dbeb4fd8306b862f2feb8cb75741a66dd25b95fa060122bf4c49fd49547"⟩
    (references us6327Routes) :=
  ⟨rfl, by decide +kernel, read_references us6327Routes⟩

def us6422Routes : List (String × String) := [
  ("limitations on credits and refunds,", "subchapter B of chapter 66"),
  ("overpayment in case of adjustments to accrued foreign taxes,", "section 905(c)"),
  ("credit or refund in case of deficiency dividends paid by a personal holding company,", "section 547"),
  ("refund, credit, or abatement of amounts disallowed by courts upon review of Tax Court decision,", "section 7486"),
  ("refund or redemption of stamps,", "chapter 69"),
  ("abatement, credit, or refund in case of jeopardy assessments,", "chapter 70"),
  ("restrictions on transfers and assignments of claims against the United States,", "section 3727 of title 31 , United States Code"),
  ("set-off of claims against amounts due the United States,", "section 3728 of title 31 , United States Code"),
  ("special provisions relating to alcohol and tobacco taxes,", "subtitle E"),
  ("credit or refund in case of deficiency dividends paid by a regulated investment company or real estate investment trust,", "section 860")]

theorem us6422 : Confirms StatutoryCases.«US:6422»
    ⟨"US:6422", "73837953fe3453be08540c0c92f2c495a2d2c60b244dfb212e3afa3585c50381"⟩
    (references us6422Routes) :=
  ⟨rfl, by decide +kernel, read_references us6422Routes⟩

def us6533Routes : List (String × String) := [
  ("period of limitation in respect of civil actions for fines, penalties, and forfeitures,", "section 2462 of Title 28 of the United States Code"),
  ("extensions of time by reason of armed service in a combat zone,", "section 7508"),
  ("suspension of running of statute until 3 years after termination of hostilities,", "section 3287 of Title 18 ")]

theorem us6533 : Confirms StatutoryCases.«US:6533»
    ⟨"US:6533", "f4c12ad6a37e316773dc4987ae18d71442dba3369a2e0bfeded248c2d08b7214"⟩
    (references us6533Routes) :=
  ⟨rfl, by decide +kernel, read_references us6533Routes⟩

def us6612Routes : List (String × String) := [
  ("interest on judgments for overpayments,", "28 U.S.C. 2411(a) "),
  ("provisions prohibiting interest on certain adjustments in tax,", "section 6413(a)"),
  ("other restrictions on interest,", "sections 2014(e) (relating to refunds attributable to foreign tax credits), 6412 (relating to floor stock refunds), 6413(d) (relating to taxes under the Federal Unemployment Tax Act), 6416 (relating to certain taxes on sales and services), 6419 (relating to the excise tax on wagering), 6420 (relating to payments in the case of gasoline used on the farm for farming purposes), and 6421 (relating to payments in the case of gasoline used for certain nonhighway purposes or by local transit systems)")]

theorem us6612 : Confirms StatutoryCases.«US:6612»
    ⟨"US:6612", "8da592b12504a312777a0cf589137dbbbef3af243493ee705817bbe6aae67dfb"⟩
    (references us6612Routes) :=
  ⟨rfl, by decide +kernel, read_references us6612Routes⟩

def us6864Routes : List (String × String) := [
  ("termination of extensions of time for payment of income tax granted to corporations expecting carrybacks in case of jeopardy,", "section 6164(h)")]

theorem us6864 : Confirms StatutoryCases.«US:6864»
    ⟨"US:6864", "ea470e7f2208417d7d66f0783d3b68e9bc71cffa1266717e20a6e66a728927c3"⟩
    (references us6864Routes) :=
  ⟨rfl, by decide +kernel, read_references us6864Routes⟩

def us6904Routes : List (String × String) := [
  ("prohibition of suits to restrain enforcement of liability of transferee, or fiduciary,", "section 7421(b)")]

theorem us6904 : Confirms StatutoryCases.«US:6904»
    ⟨"US:6904", "fc15e5c72d4f1f5cd85d6b6de9c19be47ebc93eed834c62d1c4aea69ec726ca6"⟩
    (references us6904Routes) :=
  ⟨rfl, by decide +kernel, read_references us6904Routes⟩

def us7012Routes : List (String × String) := [
  ("provisions relating to registration in connection with firearms,", "sections 5802, 5841, and 5861"),
  ("special rules with respect to registration by persons engaged in receiving wagers,", "section 4412"),
  ("provisions relating to registration in relation to the taxes on gasoline and diesel fuel,", "section 4101"),
  ("provisions relating to registration by dealers in distilled spirits, wines, and beer,", "section 5124"),
  ("penalty for failure to register,", "section 7272"),
  ("other penalties for failure to register with respect to wagering,", "section 7262")]

theorem us7012 : Confirms StatutoryCases.«US:7012»
    ⟨"US:7012", "fed3362c53b12407a879cb4f157c7b7a02b4b02c0a66e5f3045d79f1d15ce26c"⟩
    (references us7012Routes) :=
  ⟨rfl, by decide +kernel, read_references us7012Routes⟩

def us7103Routes : List (String × String) := [
  ("bond where time to pay tax or deficiency has been extended,", "section 6165"),
  ("bond to stay collection of a jeopardy assessment,", "section 6863"),
  ("bond to stay assessment and collection prior to review of a Tax Court decision,", "section 7485"),
  ("a bond to stay collection of a penalty assessed under section 6672,", "section 6672(b)"),
  ("bond in case of an election to postpone payment of estate tax where the value of a reversionary or remainder interest is included in the gross estate,", "section 6165"),
  ("the release of the lien provided for in section 6325 by furnishing the Secretary a bond,", "section 6325(a)(2)"),
  ("bond to obtain release of perishable goods which have been seized under forfeiture proceeding,", "section 7324(3)"),
  ("bond to release perishable goods under levy,", "section 6336"),
  ("bond executed by claimant of seized goods valued at $100,000 or less,", "section 7325(3)"),
  ("bond as a condition precedent to the allowance of the credit for accrued foreign taxes,", "section 905(c)"),
  ("bonds relating to alcohol and tobacco taxes,", "generally subtitle E")]

theorem us7103 : Confirms StatutoryCases.«US:7103»
    ⟨"US:7103", "ebd32458103939cfa61b1e283334f80f34b47df399158db035cd30d39f99b7fd"⟩
    (references us7103Routes) :=
  ⟨rfl, by decide +kernel, read_references us7103Routes⟩

def us7124Routes : List (String × String) := [
  ("criminal penalties for concealment of property, false statement, or falsifying and destroying records, in connection with any closing agreement, compromise, or offer of compromise,", "section 7206")]

theorem us7124 : Confirms StatutoryCases.«US:7124»
    ⟨"US:7124", "08bf016a3a1a0211f836c188d538959bce58e63beec096611d5799954d640f46"⟩
    (references us7124Routes) :=
  ⟨rfl, by decide +kernel, read_references us7124Routes⟩

def us7328Routes : List (String × String) := [
  ("the issuance of certificates of probable cause relieving officers making seizures of responsibility for damages,", "28 U. S. C. 2465"),
  ("provisions relating to forfeitures generally in connection with alcohol taxes,", "chapter 51"),
  ("provisions relating to forfeitures generally in connection with tobacco taxes,", "chapter 52"),
  ("provisions relating to forfeitures generally in connection with taxes on certain firearms,", "chapter 53")]

theorem us7328 : Confirms StatutoryCases.«US:7328»
    ⟨"US:7328", "b57d34c1695ae3dd33f2b4973ce29f8bd8a3f623288cd8d0eae50b06d329fd27"⟩
    (references us7328Routes) :=
  ⟨rfl, by decide +kernel, read_references us7328Routes⟩

def us7410Routes : List (String × String) := [
  ("provisions for collecting taxes in general,", "chapter 64"),
  ("venue in a civil action for the collection of any tax,", "section 1396 of Title 28 of the United States Code"),
  ("venue of a proceeding for the recovery of any fine, penalty, or forfeiture,", "section 1395 of Title 28 of the United States Code")]

theorem us7410 : Confirms StatutoryCases.«US:7410»
    ⟨"US:7410", "34424582a2fbf7282ace6aab1f1dc23a32232b4415383763ff6067ca35666e0b"⟩
    (references us7410Routes) :=
  ⟨rfl, by decide +kernel, read_references us7410Routes⟩

def us7437Routes : List (String × String) := [
  ("determination of amount of any tax, additions to tax, etc., in title 11 cases,", "section 505 of title 11 of the United States Code"),
  ("exclusion of tax liability from discharge in cases under title 11 of the United States Code,", "section 523 of such title 11"),
  ("recognition of tax liens in cases under title 11 of the United States Code,", "sections 545 and 724 of such title 11"),
  ("collection of taxes in connection with plans for individuals with regular income in cases under title 11 of the United States Code,", "section 1328 of such title 11"),
  ("provisions permitting the United States to be made party defendant in a proceeding in a State court for the foreclosure of a lien upon real estate where the United States may have claim upon the premises involved,", "section 2410 of Title 28 of the United States Code"),
  ("priority of lien of the United States in case of insolvency,", "section 3713(a) of title 31 , United States Code"),
  ("interest on judgments for overpayments,", "section 2411(a) of Title 28 of the United States Code"),
  ("review of a Tax Court decision,", "section 7482"),
  ("statute prohibiting suits to replevy property taken under revenue laws,", "section 2463 of Title 28 of the United States Code")]

theorem us7437 : Confirms StatutoryCases.«US:7437»
    ⟨"US:7437", "d896102f8fb0233287babd8589d9fb2ed88700b29462a84158261a2e2572c7a7"⟩
    (references us7437Routes) :=
  ⟨rfl, by decide +kernel, read_references us7437Routes⟩

def us7465Routes : List (String × String) := [
  ("rules of burden of proof in transferee proceedings,", "section 6902(a)"),
  ("authority of Tax Court to prescribe rules by which a transferee of property of a taxpayer shall be entitled to examine books, records and other evidence,", "section 6902(b)")]

theorem us7465 : Confirms StatutoryCases.«US:7465»
    ⟨"US:7465", "4062ad971df6f22971a37ea8a438ae7942f7b65fec6b13454c6c37c1e8d97eb0"⟩
    (references us7465Routes) :=
  ⟨rfl, by decide +kernel, read_references us7465Routes⟩

def us7487Routes : List (String × String) := [
  ("nonreviewability of Tax Court decisions in small claims cases,", "section 7463(b)"),
  ("authority of the Tax Court to fix fees for transcript of records,", "section 7474")]

theorem us7487 : Confirms StatutoryCases.«US:7487»
    ⟨"US:7487", "17539bfa56c26a4ae52303bed8803d7b0b29163ec5b3c14fc94ba6915f180066"⟩
    (references us7487Routes) :=
  ⟨rfl, by decide +kernel, read_references us7487Routes⟩

def us878Routes : List (String × String) := [
  ("special provisions relating to foreign educational, charitable, and other exempt organizations,", "sections 512(a) and 4948")]

theorem us878 : Confirms StatutoryCases.«US:878»
    ⟨"US:878", "88947942b45728793fbec0cf6288b1430d941a7ddc3ecfcfb7a2f4fa534b79cf"⟩
    (references us878Routes) :=
  ⟨rfl, by decide +kernel, read_references us878Routes⟩

def us885Routes : List (String × String) := [
  ("special provisions relating to foreign corporations carrying on an insurance business within the United States,", "section 842"),
  ("rules applicable in determining whether any foreign corporation is engaged in trade or business within the United States,", "section 864(b)"),
  ("adjustment of tax in case of corporations of certain foreign countries,", "section 896"),
  ("allowance of credit against the tax in case of a foreign corporation having income effectively connected with the conduct of a trade or business within the United States,", "section 906"),
  ("withholding at source of tax on income of foreign corporations,", "section 1442")]

theorem us885 : Confirms StatutoryCases.«US:885»
    ⟨"US:885", "6c3f65aec17042d2b7ddb451477098d43810a862a04170cb05fd6a45224510bb"⟩
    (references us885Routes) :=
  ⟨rfl, by decide +kernel, read_references us885Routes⟩

theorem us9001 : Confirms StatutoryCases.«US:9001»
    ⟨"US:9001", "f392cf3bee72032ed5084c29c9233a5bdbdf0ec9220f3532ff8bee48fffb9f46"⟩
    (naming "This chapter" "Title 26, Chapter 95" .mayCite
      true "Presidential Election Campaign Fund Act" .outsideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem us9031 : Confirms StatutoryCases.«US:9031»
    ⟨"US:9031", "3100500e2e2919ceab349561f9ab4354ee84f4877ed6f809ce3b48a84c66b4d2"⟩
    (naming "This chapter" "Title 26, Chapter 96" .mayCite
      true "Presidential Primary Matching Payment Account Act" .outsideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

theorem us9500 : Confirms StatutoryCases.«US:9500»
    ⟨"US:9500", "2b27c6ca09dcea2f4a0fbc4ee4a13da7a04c4ea9082fcffc1461732a9b6e4d74"⟩
    (naming "This subtitle" "Title 26, Subtitle I" .mayCite
      true "Trust Fund Code of 1981" .outsideQuotes) :=
  ⟨rfl, by decide +kernel, by intro u; cases u <;> rfl⟩

def us9834Routes : List (String × String) := [
  ("the imposition of tax on any failure of a group health plan to meet the requirements of this chapter,", "section 4980D")]

theorem us9834 : Confirms StatutoryCases.«US:9834»
    ⟨"US:9834", "232744eb4905b3b18d900f9f853a47774e4374746c71614bf6bb3965f0fbff5f"⟩
    (references us9834Routes) :=
  ⟨rfl, by decide +kernel, read_references us9834Routes⟩

theorem ca41004 : Confirms StatutoryCases.«CA:41004@RTC41004.2019542»
    ⟨"CA:41004@RTC41004.2019542", "2c74875bede64d30b158dada90fe2711c00cc93a3f6b083ce003641cca5a463f"⟩
    ⟨["“Department” means the California Department of Tax and Fee Administration."], fun x => some (TaxLaw.CheckEmergencyServices.departmentTable x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckEmergencyServices.department_text⟩

theorem ca41005 : Confirms StatutoryCases.«CA:41005@RTC41005.1974443»
    ⟨"CA:41005@RTC41005.1974443", "1f2654e3a547e77d4076d615b2e1f15b2189d1fec0f0bd1810e57275a289dfd3"⟩
    ⟨["“In this state” means within the exterior limits of the State of California and includes all territory within those limits owned by or ceded to the United States of America."], fun x => some (TaxLaw.CheckEmergencyServices.territoryTable x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckEmergencyServices.territory_text⟩

theorem ca41006 : Confirms StatutoryCases.«CA:41006@RTC41006.1976443»
    ⟨"CA:41006@RTC41006.1976443", "93b1cb6a25138ad0cd9a83faa8f04dc7e28ec33279c42c1d15104a28dc2c11fb"⟩
    ⟨["“Public agency” means this state, and any city, county, city and county, municipal corporation, public district, or public authority located in whole or in part within this state which provides or has authority to provide firefighting, police, ambulance, medical, or other emergency services."], fun x => some (TaxLaw.CheckEmergencyServices.agencyTable x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckEmergencyServices.agency_text⟩

theorem ca41007_2 : Confirms StatutoryCases.«CA:41007.2@RTC41007.2.202351119»
    ⟨"CA:41007.2@RTC41007.2.202351119", "61eab62c1cbcaed6c24a499b48a311fc235fa76a23c645bf1d7d2eb6eeb8bd59"⟩
    ⟨["(a) “Wireline communications service” shall mean a local exchange service provided at a physical location in this state that allows the user to make an outbound communication to the 911 emergency communications system.", "(b) For the purposes of the surcharge imposed by Chapter 2 (commencing with Section 41020):", "(1) A wireline communications service access line does not include a direct inward dialing number, extension, or other similar feature that routes an inbound call and cannot provide access to the 911 emergency communications system.", "(2) The number of surcharges imposed shall not exceed the total number of concurrent outbound calls that can be placed to the emergency communications system at a single point of time.", "(c) This definition shall apply only to this part.", "(d) Commencing January 1, 2023, a “wireline communications service” shall include a local exchange service provided at a physical location in this state that allows the user to make an outbound communication to the 988 Suicide and Crisis Lifeline, as defined in the Miles Hall Lifeline and Suicide Prevention Act (Article 6.3 (commencing with Section 53123.1) of Chapter 1 of Part 1 of Division 2 of Title 5 of the Government Code)."], fun x => some (TaxLaw.CheckEmergencyServices.wireTable x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckEmergencyServices.wire_text⟩

theorem ca41007_4 : Confirms StatutoryCases.«CA:41007.4@RTC41007.4.2019548»
    ⟨"CA:41007.4@RTC41007.4.2019548", "363c7e0090aed59dfbb9daf4e1895b599c1a30ff80c7173cd6f638ef500e2b88"⟩
    ⟨["“Purchase” means any transfer of title or possession, exchange, or barter, conditional or otherwise."], fun x => some (TaxLaw.CheckEmergencyServices.purchaseTable x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckEmergencyServices.purchase_text⟩

theorem ca41008 : Confirms StatutoryCases.«CA:41008@RTC41008.1976443»
    ⟨"CA:41008@RTC41008.1976443", "9c0b38d5354258145d67d1c5a410031e272276a105ad613844082ee719510a24"⟩
    ⟨["As used in this part, “month” shall mean a calendar month."], fun x => some (TaxLaw.CheckEmergencyServices.monthTable x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckEmergencyServices.month_text⟩

theorem ca41010 : Confirms StatutoryCases.«CA:41010@RTC41010.202143243»
    ⟨"CA:41010@RTC41010.202143243", "9e7653e1fa782539fb53fee11ede9f4435513c324d816b19862146cd4ca3129f"⟩
    ⟨["“Access line in this state” means a telephone line, as defined in Section 233 of the Public Utilities Code, associated with a billing address located in California."], fun x => some (TaxLaw.CheckEmergencyServices.siteTable x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckEmergencyServices.site_text⟩

theorem ca41012 : Confirms StatutoryCases.«CA:41012@RTC41012.1976443»
    ⟨"CA:41012@RTC41012.1976443", "c70267909d56f57bcca64dd7953334c4f972d8c999ddbb6b5ba008cd9caa0f44"⟩
    ⟨["“Public telephone” means any coin-operated telephone provided by the serving telephone company accessible to the public."], fun x => some (TaxLaw.CheckEmergencyServices.telephoneTable x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckEmergencyServices.telephone_text⟩

theorem ca41013 : Confirms StatutoryCases.«CA:41013@RTC41013.20227477»
    ⟨"CA:41013@RTC41013.20227477", "2ec8f7f1a1b9f4e776d98e83024d33e270fe784ee7c80fc706749adb50cc0bdb"⟩
    ⟨["“Surcharge” means a tax or taxes levied by this state. Commencing January 1, 2023, “surcharge,” or “surcharges” as used in this part, refers to two separate charges, one related to 911 service and one related to 988 service."], fun x => some (TaxLaw.CheckEmergencyServices.surchargeTable x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckEmergencyServices.surcharges_text⟩

theorem ca5704 : Confirms StatutoryCases.«CA:5704@RTC5704.19711759»
    ⟨"CA:5704@RTC5704.19711759", "96910139b1c89fc9eea485f8eaf54ce1a793a7cf47f4ebd186b4cf25d0ab8cea"⟩
    ⟨["“Owner” means the owner of a racehorse or his agent. Any other person claiming, possessing or controlling a racehorse shall provide the name and address of the owner thereof or his agent upon the request of the assessor."], fun x => some (TaxLaw.CheckRacehorseTaxes.predictOwner x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckRacehorseTaxes.owner_answer⟩

theorem ca5706 : Confirms StatutoryCases.«CA:5706@RTC5706.1972665»
    ⟨"CA:5706@RTC5706.1972665", "856b39bdd9eef946d20e10c5b62bca47c172c1bcab90c9f3a26a66f24d9ddd07"⟩
    ⟨["“Current calendar year” means the yearly period from the first day of January to the last day of December, inclusive for which the tax is imposed."], fun x => some (TaxLaw.CheckRacehorseTaxes.predictYear false x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckRacehorseTaxes.year_answer false⟩

theorem ca5707 : Confirms StatutoryCases.«CA:5707@RTC5707.1972665»
    ⟨"CA:5707@RTC5707.1972665", "e6b4b9355608e0b758c8dd3c05b479b032af2530695ec679ffccf1bf50c35b16"⟩
    ⟨["“Previous calendar year” means the calendar year immediately preceding the calendar year for which the annual tax is imposed."], fun x => some (TaxLaw.CheckRacehorseTaxes.predictYear true x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckRacehorseTaxes.year_answer true⟩

theorem ca5719 : Confirms StatutoryCases.«CA:5719@RTC5719.19711759»
    ⟨"CA:5719@RTC5719.19711759", "dbd94a7964bac64d6c246e3f2536fee16a8beebd891362b1937f3d8f32439cef"⟩
    ⟨["“Live foal” means a foal which has lived for a period of three days or more."], fun x => some (TaxLaw.CheckRacehorseTaxes.predictLive x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckRacehorseTaxes.live_answer⟩

theorem ca5720_6 : Confirms StatutoryCases.«CA:5720.6@RTC5720.6.1972665»
    ⟨"CA:5720.6@RTC5720.6.1972665", "8557729953f892488b7e1a73bec47cb08b87bda64dde92b5d8da6aa8787531af"⟩
    ⟨["“Domicile” means:", "(a) The home ranch on January 1 of the current calendar year of the owner of a racehorse or other place where the horse is quartered when not racing or in training to race.", "(b) The residence on January 1 of the current calendar year of the owner of any racehorse that is not quartered at a home ranch or other location when not racing or in training to race."], fun x => some (TaxLaw.CheckRacehorseTaxes.predictHome x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckRacehorseTaxes.home_answer⟩

theorem ca5720 : Confirms StatutoryCases.«CA:5720@RTC5720.19711759»
    ⟨"CA:5720@RTC5720.19711759", "eea1edb69417e21a319c61cee046ac426ec0ba341ee34cfb7c368cdf643c42b9"⟩
    ⟨["“Stud fee” is the sum of money charged by a stallion owner for the mating of his stallion to a broodmare."], fun x => some (TaxLaw.CheckRacehorseTaxes.predictFee x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckRacehorseTaxes.fee_answer⟩

theorem ca5761 : Confirms StatutoryCases.«CA:5761@RTC5761.1972665»
    ⟨"CA:5761@RTC5761.1972665", "e5e76be18766a0fdc71bc7b5008c341a66d9f71a79522ade46992fb7ad127793"⟩
    ⟨["The tax imposed pursuant to this part shall be determined as of 12:01 a. m. January 1 of the calendar year for which it is imposed and shall be immediately due and payable to the tax collector of the county in which the racehorse is domiciled."], fun x => some (TaxLaw.CheckRacehorseTaxes.predictDue x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckRacehorseTaxes.due_answer⟩

theorem ca5768 : Confirms StatutoryCases.«CA:5768@RTC5768.1972665»
    ⟨"CA:5768@RTC5768.1972665", "93a0cc34cdc7c44cc3c34bfd299ca07d335051ecfb7779902a82d898a534abbd"⟩
    ⟨["Upon request of the assessor, an owner of racehorses of a type subject to the tax imposed by this part shall make available at his principal place of business, principal location or principal address in California or at any place mutually agreeable to the assessor and the owner, a true copy of business records relevant to the number and type of racehorses located in any county of the state during any taxable period and the number of days spent in each county during that period. Records referred to in this section shall be retained by the owner for a period of five years from the date any tax to which they relate becomes due."], fun x => some (TaxLaw.CheckRacehorseTaxes.predictRecords x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckRacehorseTaxes.records_answer⟩

theorem ca5781 : Confirms StatutoryCases.«CA:5781@RTC5781.19711759»
    ⟨"CA:5781@RTC5781.19711759", "a0d1806cb7766825d2e3909f398144dcc2dbc4558efef250ab81fb43d1e012c3"⟩
    ⟨["The State Board of Equalization shall make such reasonable rules and regulations and prepare such forms as are necessary to carry out the intent and purposes of this part."], fun x => some (TaxLaw.CheckRacehorseTaxes.predictBoard x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckRacehorseTaxes.board_answer⟩

theorem ca5783 : Confirms StatutoryCases.«CA:5783@RTC5783.1983128135»
    ⟨"CA:5783@RTC5783.1983128135", "56a7a8cf005e1558b9b29ec33f546f9fc00327f5adb96211aba2797ea0017037"⟩
    ⟨["The auditor of the county in which a report is filed shall transfer any taxes paid pursuant to this part belonging to another county as shown on the report, together with a copy of the report, in order that the auditor of any county receiving transferred funds can allocate them in the manner provided for in Section 5790."], fun x => some (TaxLaw.CheckRacehorseTaxes.predictTransfer x)⟩ :=
  ⟨rfl, by decide +kernel, TaxLaw.CheckRacehorseTaxes.transfer_answer⟩

private def reports0 : List Report := [
  report ca105 ``ca105
    "2020 年第 58 章 SB 364 §4 所列替代版的 (b) 以第 4.5 章启动为必要条件。该法 §2 所增 §88(a) 对应 2020-11-03 提案 15 §6 增订州宪法 XIII A §2.5。州务卿宣布赞成 8,213,054、反对 8,885,569，未获过半。州宪法 II §10(a) 的第五日规则未触发。第 4.5 章依 §88(b) 于 2021-01-01 废止，原拟 §83.5 也未施行。本版在 2025 年对所有财产均为 outside，§3 版本的条件废止同样没有触发。"
    "仅证明所列替代版本在 2025 年未施行。原版在具体财产上的分类和 §73 的独立规定另行适用。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=105.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip", "https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=201920200SB364", "https://vig.cdn.sos.ca.gov/2020/general/pdf/topl.pdf#page=7", "https://elections.cdn.sos.ca.gov/sov/2020-general/sov/official-dec-vote-results-bm.pdf", "https://www.sos.ca.gov/administration/news-releases-and-advisories/2020-news-releases-and-advisories/ap20116", "https://www.senate.ca.gov/system/files/2026-04/2025-26_california_and_us_constitution.pdf#page=198", "https://boe.ca.gov/proptaxes/pdf/lta20056.pdf#page=2"],
  report ca106 ``ca106
    "2020 年第 58 章 SB 364 §6 所列替代版的 (b) 以第 4.5 章启动为必要条件。该法 §2 所增 §88(a) 对应 2020-11-03 提案 15 §6 增订州宪法 XIII A §2.5。州务卿宣布赞成 8,213,054、反对 8,885,569，未获过半。州宪法 II §10(a) 的第五日规则未触发。第 4.5 章依 §88(b) 于 2021-01-01 废止，原拟 §83.5 也未施行。本版在 2025 年对所有财产均为 outside，§5 版本的条件废止同样没有触发。"
    "仅证明所列替代版本在 2025 年未施行。原版在具体财产上的分类和 §73 的独立规定另行适用。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=106.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip", "https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=201920200SB364", "https://vig.cdn.sos.ca.gov/2020/general/pdf/topl.pdf#page=7", "https://elections.cdn.sos.ca.gov/sov/2020-general/sov/official-dec-vote-results-bm.pdf", "https://www.sos.ca.gov/administration/news-releases-and-advisories/2020-news-releases-and-advisories/ap20116", "https://www.senate.ca.gov/system/files/2026-04/2025-26_california_and_us_constitution.pdf#page=198", "https://boe.ca.gov/proptaxes/pdf/lta20056.pdf#page=2"],
  report ca10701 ``ca10701
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=10701.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca11201 ``ca11201
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=11201.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca11901 ``ca11901
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。1967 年第 1332 章 §1 编为第 6.7 部，§§2–4 未编入。“This act” 保留整部法案。联邦 §4361 不动产让与印花税自 1968-01-01 停征，后废止。该章 §4 另规定此后若联邦重征，次一财政年度起停用。2025 年加州立法分析办公室仍以本法为现行授权。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=11901.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip", "https://supreme.courts.ca.gov/sites/default/files/supremecourt/default/documents/8-s222329-app-req-jud-notice-090415.pdf#page=27", "https://lao.ca.gov/BallotAnalysis/Initiative/2025-004", "https://www.courts.ca.gov/opinions/archive/A161244M.PDF#page=18", "https://www.govinfo.gov/content/pkg/STATUTE-79/pdf/STATUTE-79-Pg136.pdf#page=13", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleD.htm"],
  report ca13201 ``ca13201
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=13201.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca13303 ``ca13303
    "1982-06-08 第 6 号公投案增订。州主计长的法规汇编同时收录本条及 1982 年第 1535 章 §15 增订的同号分摊公式。本公投版涵盖 2025 全年。"
    "按 §16，议会须为 §13302 所征遗产税的征收和管理两项职能作出规定。此项职责无需个案事实。§13302 以应付联邦遗产税为前提，按归属加州财产的联邦州死亡税抵免额计税，受州联邦合计税负上限约束。州主计长说明，自 2005-01-01 起死亡者的该抵免已取消，2025 年死亡者无需报加州遗产税表。更早死亡者须按死亡日及联邦 706 表申报情况另核。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?sectionNum=13303.&lawCode=RTC", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?sectionNum=13302.&lawCode=RTC", "https://sco.ca.gov/Files-ARD-Tax-Info/estate_lawreg_lawreg.pdf#page=20", "https://www.sco.ca.gov/ardtax_estate_tax.html", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=16."],
  report ca13810_3 ``ca13810_3
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。§13810.4 涵盖颁布前后死亡的被继承人。命名适用不代表 2025 年另生遗产税。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。 “may be cited” 给出可用引称。这里的 assignedName 专指含 “known” 等明文命名指令。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=13810.3.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=13810.4."],
  report ca13820_12 ``ca13820_12
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。§13820.13 涵盖颁布前后死亡的被继承人。命名适用不代表 2025 年另生遗产税。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。 “may be cited” 给出可用引称。这里的 assignedName 专指含 “known” 等明文命名指令。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=13820.12.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=13820.13."],
  report ca16700 ``ca16700
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。名称仍在法典中。税额另取决于 §16710 的联邦抵免。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=16700.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=16710.", "https://www.sco.ca.gov/ardtax_taxinfo_estate_distribution.html"],
  report ca17001 ``ca17001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=17001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca19850 ``ca19850
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。2007 年第 606 章 §1 增订第 10.3 部。此处保留原句 “This act” 的指称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19850.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca1 ``ca1
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。“This act” 指 1939 年第 154 章所立的税法典，§1 位于总则。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=1.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca20501 ``ca20501
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20501.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca20581 ``ca20581
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。依 1984 年第 1578 章 §5，该版本自 1985-07-01 适用。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20581.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca20625 ``ca20625
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20625.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca20639 ``ca20639
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。§20639.13 明定该章自 2019-07-01 实施。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20639.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20639.13."],
  report ca20640 ``ca20640
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20640.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca20800 ``ca20800
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=20800.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca21001 ``ca21001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=21001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca23001 ``ca23001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=23001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca25139 ``ca25139
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。原文明确指定 §§25120 至 25139，含两端。名称范围由列明的号段决定。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。 “may be cited” 给出可用引称。这里的 assignedName 专指含 “known” 等明文命名指令。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=25139.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca30001 ``ca30001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=30001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca31201 ``ca31201
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=31201.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca32001 ``ca32001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=32001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca38101 ``ca38101
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=38101.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca40001 ``ca40001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=40001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca41001 ``ca41001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca43001 ``ca43001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca43800 ``ca43800
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=43800.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca44000 ``ca44000
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=44000.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca45001 ``ca45001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=45001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca46001 ``ca46001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=46001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca50101 ``ca50101
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=50101.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca55001 ``ca55001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=55001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca5800 ``ca5800
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5800.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca5900 ``ca5900
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5900.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca60001 ``ca60001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。依 1994 年第 912 章 §26，该部自 1995-07-01 实施。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=60001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca6001 ``ca6001
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6001.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca6005 ``ca6005
    "1994 年第 1200 章 §46 修订，自 1994-09-30 生效。CDTFA 沿革所列此版涵盖 2025 全年。"
    "依 §6002，本章定义用于第 2 编第 1 部销售和使用税，具体语境另有要求时从其要求。按当事人的身份逐一核对本条列明的 24 类主体。其他团体或组合须作为一个整体行动。includes 为开放列举，false 仅表示未命中本条所列身份。还须结合 §§5、19，后者在第 2 编另列遗嘱执行人、遗产管理人、受让人等。主体身份本身不产生纳税义务。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?sectionNum=6005.&lawCode=RTC", "https://cdtfa.ca.gov/lawguides/vol1/sutl/6005.html", "https://cdtfa.ca.gov/lawguides/vol1/sutl/6002.html", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19."],
  report ca6013 ``ca6013
    "1941 年第 36 章增订，州法典及 CDTFA 均保留此版，涵盖 2025 全年。"
    "依 §6002，本章定义用于第 2 编第 1 部销售和使用税，具体语境另有要求时从其要求。给定符合 §6005 列举的主体，本条涵盖其从事或促成、以取得直接或间接收益、利益或优势为目的的活动。无需实际盈利或完成零售。输入要核实的是活动目的。includes 为开放列举，false 仅表示未命中这一路径。对 §19 另列而未按 §6005 归类的主体，仍须按 §§5、19 核实其身份。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?sectionNum=6013.&lawCode=RTC", "https://cdtfa.ca.gov/lawguides/vol1/sutl/6013.html", "https://cdtfa.ca.gov/lawguides/vol1/sutl/6002.html", "https://cdtfa.ca.gov/lawguides/vol1/sutl/6005.html", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5.", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=19."],
  report ca6016 ``ca6016
    "1941 年第 36 章版涵盖 2025 全年。2026 年第 23 章（SB 122）§9 于 2026-06-29 生效。依新 §6016(b)，将数字产品及相关著作权或专利权益纳入的修订从 2027-01-01 起施行。"
    "依 §6002，本章定义用于第 2 编第 1 部销售和使用税，具体语境另有要求时从其要求。动产可看见、称重、测量、感觉、触摸或以其他方式感知，即满足本条标准。输入须列明感知能力。另依 §6016.3，出租人有权在违约或租约终止时拆除的租赁固定装置计入，同一出租人也出租该不动产时除外。§6016.5 排除已安装的电话、电报、输配电线路及其支撑杆塔或管道，安装前采购的零件另计。这些特别条款须另核。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?sectionNum=6016.&lawCode=RTC", "https://cdtfa.ca.gov/lawguides/vol1/sutl/6016.html", "https://cdtfa.ca.gov/lawguides/vol1/sutl/6002.html", "https://cdtfa.ca.gov/lawguides/vol1/sutl/6016-3.html", "https://cdtfa.ca.gov/lawguides/vol1/sutl/6016-5.html", "https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202520260SB122"],
  report ca6017 ``ca6017
    "1941 年第 36 章增订，州法典及 CDTFA 均保留此版，涵盖 2025 全年。"
    "依 §6002，本章定义用于第 2 编第 1 部销售和使用税，具体语境另有要求时从其要求。以地点是否处在加州外部边界内为事实输入。边界内属于或割让给美国的领土一律计入。地理归属不能单独决定联邦区域内交易的应税性，联邦授权及向美国销售的豁免另见 4 USC §§105–110 和 RTC §6381。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?sectionNum=6017.&lawCode=RTC", "https://cdtfa.ca.gov/lawguides/vol1/sutl/6017.html", "https://cdtfa.ca.gov/lawguides/vol1/sutl/6002.html", "https://cdtfa.ca.gov/lawguides/vol1/sutl/6381.html", "https://uscode.house.gov/us/usc/119-124/t4/s105/"],
  report ca6025 ``ca6025
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。 “shall be known as and referred to as” 规定援引该章时的名称。单凭该句不能推出主动引用该章或违反者受罚。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6025.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca6040 ``ca6040
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。§6049.5(a) 明定该章 2019-10-01 施行，(b) 并有可分条款。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。 “shall be known as and referred to as” 规定援引该章时的名称。单凭该句不能推出主动引用该章或违反者受罚。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6040.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=6049.5."],
  report ca7080 ``ca7080
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7080.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca7200 ``ca7200
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7200.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca7221 ``ca7221
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7221.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca7251 ``ca7251
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7251.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca7284_8 ``ca7284_8
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。§7284.16 明定该章 2031-01-01 才停止施行并废止。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7284.8.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7284.16."],
  report ca7301 ``ca7301
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。沿革区分法案生效与该部依 2000 年第 1053 章 §53 自 2002-01-01 实施。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=7301.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report ca8601 ``ca8601
    "2023–24 和 2025–26 会期的正文、版本和目录编号一致。会期内未发现针对本条的变更，2025 年可依原文认定名称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=8601.", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2023.zip", "https://downloads.leginfo.legislature.ca.gov/pubinfo_2025.zip"],
  report us1023 ``us1023
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "公司分配抵减税基与船舶建造各查其本法。第 (2) 项目的地是 46 USC 第 533 章整章。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s1023/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapO-partII-sec1023.htm", "https://uscode.house.gov/us/usc/119-149/t26/s1023/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html", "https://uscode.house.gov/us/usc/119-138/t46/s53303/"],
  report us1063 ``us1063
    "P.L.119-21 §70437(a) 将既有 §1062 船舶转引移为 §1063。依 (c)，该节修订适用于 2025-07-04 后开始的税年的出售或交换。2025 历年交易沿旧 §1062 核对，7 月 4 日以后开始的税年按新号核对，转引的两个目的地相同。"
    "第 (1) 项提及第 573 章作背景，直接指 46 USC §57307。该条须核交通部长、以旧换新款和新船税基等条件。第 (2) 项另指 46 USC 第 533 章建造储备基金。航运事项不由新 §1062 的农地出售规则决定。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s1063/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapO-partIV-sec1062.htm", "https://uscode.house.gov/us/usc/119-149/t26/s1063/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html", "https://uscode.house.gov/us/usc/119-138/t46/s57307/", "https://uscode.house.gov/us/usc/119-138/t46/s53303/"],
  report us12 ``us12
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "公司、免税组织、累积盈余税与个人控股公司税各有独立适用条件。第 (2) 项指第 1 章 G 分章 I、II 两部分。§55 的本届修正从 2025 年底以后开始的税年起适用。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s12/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapA-partII-sec12.htm", "https://uscode.house.gov/us/usc/119-149/t26/s12/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us1505 ``us1505
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "第 (1) 项按字面指向 §6503(a)(1) 的一般时效暂停规则。合并申报时同组其他公司的范围须另查 §6503(a)(2)。关联营业所得或扣除分配依 §482。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s1505/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap6-subchapA-sec1505.htm", "https://uscode.house.gov/us/usc/119-149/t26/s1505/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html", "https://uscode.house.gov/us/usc/119-138/t26/s6503/"],
  report us153 ``us153
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "遗产及信托、非居民外国人、婚姻身份分别查目标条文。§151 出现在提问背景，首项目的地为 §642(b)。实际免税额和适用年度另核。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s153/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapB-partV-sec153.htm", "https://uscode.house.gov/us/usc/119-149/t26/s153/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us2046 ``us2046
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "即使标题为放弃财产权益，本条只有查阅指示。是否构成有效的合格放弃及其生效后果依 §2518。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s2046/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleB-chap11-subchapA-partIII-sec2046.htm", "https://uscode.house.gov/us/usc/119-149/t26/s2046/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us226 ``us226
    "P.L.119-21 §§70201(a)、70202(a) 将原 §224 先改为 §225、再改为 §226。同法 §§70201(j)、70202(g) 自 2024-12-31 后开始的税年起适用。2025 历年使用新号。"
    "旧 §224 与新 §226 均指 §691。死者相关扣除的归属、时点与金额由 §691 本身决定。新 §224 的小费和新 §225 的加班报酬各有独立规则。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s226/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapB-partVII-sec224.htm", "https://uscode.house.gov/us/usc/119-149/t26/s226/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us3128 ``us3128
    "GPO 2024 版和 OLRC 119-138、119-149 的目录层级与引称正文一致，第 119 届国会修法对照未列本条。2025 年可按本条引称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。 “may be cited” 给出可用引称。这里的 assignedName 专指含 “known” 等明文命名指令。"
    ["https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleC-chap21-subchapC-sec3128.htm", "https://uscode.house.gov/us/usc/119-138/t26/s3128/", "https://uscode.house.gov/us/usc/119-149/t26/s3128/"],
  report us3233 ``us3233
    "GPO 2024 版和 OLRC 119-138、119-149 的目录层级与引称正文一致，第 119 届国会修法对照未列本条。2025 年可按本条引称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。 “may be cited” 给出可用引称。这里的 assignedName 专指含 “known” 等明文命名指令。"
    ["https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleC-chap22-subchapD-sec3233.htm", "https://uscode.house.gov/us/usc/119-138/t26/s3233/", "https://uscode.house.gov/us/usc/119-149/t26/s3233/"],
  report us3311 ``us3311
    "GPO 2024 版和 OLRC 119-138、119-149 的目录层级与引称正文一致，第 119 届国会修法对照未列本条。2025 年可按本条引称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。 “may be cited” 给出可用引称。这里的 assignedName 专指含 “known” 等明文命名指令。"
    ["https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleC-chap23-sec3311.htm", "https://uscode.house.gov/us/usc/119-138/t26/s3311/", "https://uscode.house.gov/us/usc/119-149/t26/s3311/"],
  report us37 ``us37
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "§6401 确定哪些金额算多缴，抵充、退税和申请期限另依 §§6402、6511 等判断。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s37/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapA-partIV-subpartC-sec37.htm", "https://uscode.house.gov/us/usc/119-149/t26/s37/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us4084 ``us4084
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "燃油税减免、受款资格、使用情形及重复退抵限制分别依 §§6420、6421、6427 核定。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s4084/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleD-chap32-subchapA-partIII-subpartA-sec4084.htm", "https://uscode.house.gov/us/usc/119-149/t26/s4084/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"]]

private def reports1 : List Report := [
  report us4227 ``us4227
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "向印第安部落政府或其下属单位销售时，免税资格和用途限制依 §7871 判定。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s4227/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleD-chap32-subchapG-sec4227.htm", "https://uscode.house.gov/us/usc/119-149/t26/s4227/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us4405 ``us4405
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "指向 §§4421–4423 全部三条及 F 编。处罚和征管程序各依被引规定，不因索引而自动适用。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s4405/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleD-chap35-subchapA-sec4405.htm", "https://uscode.house.gov/us/usc/119-149/t26/s4405/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us4414 ``us4414
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "指向 §§4421–4423 全部三条及 F 编。须另核所问征管或处罚规定的适用范围。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s4414/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleD-chap35-subchapB-sec4414.htm", "https://uscode.house.gov/us/usc/119-149/t26/s4414/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us4484 ``us4484
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "征管和处罚查 F 编，部落政府用途的例外查 §7871。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s4484/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleD-chap36-subchapD-sec4484.htm", "https://uscode.house.gov/us/usc/119-149/t26/s4484/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us5 ``us5
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "个人税率、扣缴、替代最低税与特别减税须分别适用目标条文。§55 的 2025 年修正依 P.L.119-21 §70107(d) 从 2025 年底以后开始的税年起适用。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s5/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapA-partI-sec5.htm", "https://uscode.house.gov/us/usc/119-149/t26/s5/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us5003 ``us5003
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "逐项区分免税、暂不缴税、免税移出和损失处理。用途、主体、材料及相关条件由各目标条款核定。第 (10)、(12) 项是关税法引用。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s5003/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleE-chap51-subchapA-partI-subpartA-sec5003.htm", "https://uscode.house.gov/us/usc/119-149/t26/s5003/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us5068 ``us5068
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "F 编覆盖核定、征收及退税等一般程序。具体程序和期限取决于所问税款。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s5068/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleE-chap51-subchapA-partI-subpartE-sec5068.htm", "https://uscode.house.gov/us/usc/119-149/t26/s5068/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us5216 ``us5216
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "“本分章第一部分”指 E 编第 51 章 C 分章 I 部分。具体义务由该部分确定。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s5216/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleE-chap51-subchapC-partII-subpartA-sec5216.htm", "https://uscode.house.gov/us/usc/119-149/t26/s5216/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us5244 ``us5244
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "变性酒精的免税提取及许可分别指向 §§5214(a)(1)、5271，提取地点、用途和手续等要件另核。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s5244/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleE-chap51-subchapC-partII-subpartD-sec5244.htm", "https://uscode.house.gov/us/usc/119-149/t26/s5244/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us5403 ``us5403
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "三项目的地包括 31 USC §9303。担保要求及可接受的债务凭证由被引规则确定。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s5403/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleE-chap51-subchapG-partI-sec5403.htm", "https://uscode.house.gov/us/usc/119-149/t26/s5403/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us5512 ``us5512
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "浓缩香料涉及的税务后果与适用范围须依 §5001(a)(6) 判断。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s5512/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleE-chap51-subchapH-partII-sec5512.htm", "https://uscode.house.gov/us/usc/119-149/t26/s5512/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us5558 ``us5558
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "仅指向 §7608。权限范围及适用条件由该条决定。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s5558/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleE-chap51-subchapI-sec5558.htm", "https://uscode.house.gov/us/usc/119-149/t26/s5558/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us5663 ``us5663
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "“第四部分”指 E 编第 51 章 J 分章 IV 部分。具体责任另核。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s5663/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleE-chap51-subchapJ-partII-sec5663.htm", "https://uscode.house.gov/us/usc/119-149/t26/s5663/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us6117 ``us6117
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "仅指向 §4102，资料和适格查阅人的范围以该条及其规定为准。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s6117/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap61-subchapB-sec6117.htm", "https://uscode.house.gov/us/usc/119-149/t26/s6117/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us6207 ``us6207
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "核定争议、例外、拍卖所得分配和时效各依被引规则。第 (4) 项提及第 52 章作背景，实际指向 §5703。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s6207/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap63-subchapA-sec6207.htm", "https://uscode.house.gov/us/usc/119-149/t26/s6207/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us6216 ``us6216
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "第 (4) 项 C 分章属第 63 章。合伙审查制度须核税年和适用的过渡规则。其余三项各指向独立程序。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s6216/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap63-subchapB-sec6216.htm", "https://uscode.house.gov/us/usc/119-149/t26/s6216/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us6327 ``us6327
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "留置权、破产免债、美国政府参加诉讼与无力清偿时的优先权按第 11、26、28、31 编各自条件判断。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s6327/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap64-subchapC-partII-sec6327.htm", "https://uscode.house.gov/us/usc/119-149/t26/s6327/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us6422 ``us6422
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "退抵时效、欠额红利、抵销、债权让与等各依直接引用的法典条款或章节核定。第 (7)、(8) 项分别指 31 USC §§3727、3728。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s6422/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap65-subchapB-sec6422.htm", "https://uscode.house.gov/us/usc/119-149/t26/s6422/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us6533 ``us6533
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "第 (3) 项印有三年。P.L.110-329 已把 18 USC §3287 的该期间改为五年，该规定仅适用刑事事项（Kellogg Brown & Root，575 U.S. 650）。期间、触发及终点须查现行规则。民事期限依其自身依据判断。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s6533/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap66-subchapD-sec6533.htm", "https://uscode.house.gov/us/usc/119-149/t26/s6533/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html", "https://uscode.house.gov/us/usc/119-138/t18/s3287/", "https://www.supremecourt.gov/opinions/boundvolumes/575BV.pdf#page=734"],
  report us6612 ``us6612
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "第 (a) 款仍印 28 USC §2411(a)。P.L.97-164 删除 (a) 标号并删去 (b)，实文现为整条 §2411。计息对象、期间和利率各有独立要件。第 (c) 款列出七项目的地。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s6612/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap67-subchapB-sec6612.htm", "https://uscode.house.gov/us/usc/119-149/t26/s6612/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html", "https://uscode.house.gov/us/usc/119-138/t28/s2411/"],
  report us6864 ``us6864
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "预计亏损回溯的公司延期纳税是否因征收风险终止，依 §6164(h) 判定。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s6864/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap70-subchapA-partII-sec6864.htm", "https://uscode.house.gov/us/usc/119-149/t26/s6864/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us6904 ``us6904
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "受让人和受托人责任的禁诉范围及例外另查 §7421(b)。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s6904/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap71-sec6904.htm", "https://uscode.house.gov/us/usc/119-149/t26/s6904/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us7012 ``us7012
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "六项索引用于查阅对应规定，具体义务须按相应税种分别判断。P.L.119-21 §70521(i) 改动的 §4101(a)(1) 涉及 2024 年底以后生产的运输燃料。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s7012/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap72-subchapB-sec7012.htm", "https://uscode.house.gov/us/usc/119-149/t26/s7012/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us7103 ``us7103
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "第 (a)(4) 项仍印 §6672(b)。P.L.104-168 §901 将原担保款改为 (c)，新 (b) 是预先通知，对 1996-06-30 后拟作的核定适用。各担保、暂缓和金额条件应依现行目的条判断。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s7103/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap73-sec7103.htm", "https://uscode.house.gov/us/usc/119-149/t26/s7103/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html", "https://uscode.house.gov/us/usc/119-138/t26/s6672/"],
  report us7124 ``us7124
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "所引 §7206 的刑事责任、主观要件及适用事实须独立判断。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s7124/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap74-sec7124.htm", "https://uscode.house.gov/us/usc/119-149/t26/s7124/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us7328 ``us7328
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "28 USC §2465 和 E 编第 51、52、53 章各有自己的适用范围，具体法律后果逐项另核。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s7328/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap75-subchapC-partII-sec7328.htm", "https://uscode.house.gov/us/usc/119-149/t26/s7328/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us7410 ``us7410
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "一般征收指第 64 章，税款及罚没案件的司法审理地点分别指向 28 USC §§1396、1395。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s7410/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap76-subchapA-sec7410.htm", "https://uscode.house.gov/us/usc/119-149/t26/s7410/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us7437 ``us7437
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "第 (7) 项仍印 28 USC §2411(a)，实文经 P.L.97-164 改为整条 §2411。其余涉及破产、优先权和复核等，按目标条款及实际程序判断。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s7437/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap76-subchapB-sec7437.htm", "https://uscode.house.gov/us/usc/119-149/t26/s7437/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html", "https://uscode.house.gov/us/usc/119-138/t28/s2411/"],
  report us7465 ``us7465
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "受让人案件的举证责任和证据查阅分别查 §6902(a)、(b)。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s7465/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap76-subchapC-partII-sec7465.htm", "https://uscode.house.gov/us/usc/119-149/t26/s7465/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us7487 ``us7487
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "第 (1) 项按 §7463(b) 判断小额税务案件裁判的终局性，第 (2) 项按 §7474 判断记录副本收费权限。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s7487/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleF-chap76-subchapD-sec7487.htm", "https://uscode.house.gov/us/usc/119-149/t26/s7487/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us878 ``us878
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "外国免税机构涉及的非相关营业收入及基金会税须分别查 §§512(a)、4948。免税资格和境内联系须另认定。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s878/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapN-partII-subpartA-sec878.htm", "https://uscode.house.gov/us/usc/119-149/t26/s878/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us885 ``us885
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "外国公司的保险业务、境内经营、税额调整、抵免和扣缴均由目标条文判断。P.L.119-21 §70302(b)(9) 改 §864(g)(2)，该处转引指 (b)。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s885/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapN-partII-subpartB-sec885.htm", "https://uscode.house.gov/us/usc/119-149/t26/s885/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://www.govinfo.gov/content/pkg/PLAW-119publ21/html/PLAW-119publ21.htm", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html"],
  report us9001 ``us9001
    "GPO 2024 版和 OLRC 119-138、119-149 的目录层级与引称正文一致，第 119 届国会修法对照未列本条。2025 年可按本条引称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。 “may be cited” 给出可用引称。这里的 assignedName 专指含 “known” 等明文命名指令。"
    ["https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleH-chap95-sec9001.htm", "https://uscode.house.gov/us/usc/119-138/t26/s9001/", "https://uscode.house.gov/us/usc/119-149/t26/s9001/"],
  report us9031 ``us9031
    "GPO 2024 版和 OLRC 119-138、119-149 的目录层级与引称正文一致，第 119 届国会修法对照未列本条。2025 年可按本条引称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。 “may be cited” 给出可用引称。这里的 assignedName 专指含 “known” 等明文命名指令。"
    ["https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleH-chap96-sec9031.htm", "https://uscode.house.gov/us/usc/119-138/t26/s9031/", "https://uscode.house.gov/us/usc/119-149/t26/s9031/"],
  report us9500 ``us9500
    "GPO 2024 版和 OLRC 119-138、119-149 的目录层级与引称正文一致，第 119 届国会修法对照未列本条。2025 年可按本条引称。"
    "三项只问本条有无明文。未明示许可不等于禁止，也不处理该名称所指制度中的纳税或给付。 “may be cited” 给出可用引称。这里的 assignedName 专指含 “known” 等明文命名指令。"
    ["https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleI-sec9500.htm", "https://uscode.house.gov/us/usc/119-138/t26/s9500/", "https://uscode.house.gov/us/usc/119-149/t26/s9500/"],
  report us9834 ``us9834
    "2024 年版、119-138 和 119-149 正文及段号一致。第 119 届两会期变动表截至 P.L.119-149 未列本条。"
    "团体医疗计划责任、义务人及减免依 §4980D。P.L.119-75 于 2026 年新增 (g) 指向 §9826，不据此改变 2025 年的责任。"
    ["https://uscode.house.gov/us/usc/119-138/t26/s9834/", "https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleK-chap100-subchapC-sec9834.htm", "https://uscode.house.gov/us/usc/119-149/t26/s9834/", "https://uscode.house.gov/us/usc/119-138/t26/s7806/", "https://uscode.house.gov/classification/tbl119cd_1st.html", "https://uscode.house.gov/classification/tbl119cd_2nd.html", "https://uscode.house.gov/us/usc/119-138/t26/s4980D/", "https://www.govinfo.gov/content/pkg/PLAW-119publ75/html/PLAW-119publ75.htm"]]

private def reports2 : List Report := [
  report ca41004 ``ca41004
    "SB 96 第 2 节于 2019-07-01 重订。本编 2025 年使用 CDTFA 名称。"
    "对任一候选机构，只有 California Department of Tax and Fee Administration 符合本编 Department 的定义。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41004.", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41004.html", "https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=201920200SB96"],
  report ca41005 ``ca41005
    "原始版本键含 1974。州议会沿革表第 1364 页记载本条由 1976 年第 443 章增订。2025 年州界定义全年有效，10 月 1 日起 18 CCR §2436(a)(10) 同文。"
    "核对全部疆界、联邦所有、向联邦割让的事实组合。州界内的联邦土地计入。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41005.", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41005.html", "https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1978/78Vol4_StatRecord.pdf#page=920", "https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2436.html"],
  report ca41006 ``ca41006
    "第 443 章增订，2025-10-01 起 18 CCR §§2436(a)(18)、2438(f) 同列本州和符合要件的地方机构。"
    "输入机构种类、州内位置和已提供或有权提供的任一紧急服务，判定本编公共机构身份。没有任何此类服务时相应项填 none。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41006.", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41006.html", "https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2436.html", "https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2438.html"],
  report ca41007_2 ``ca41007_2
    "SB 889 第 19 节于 2024-01-01 生效，(d) 已更正为固定线路，2023 年起的 988 纳入条款适用于 2025 全年。"
    "限定本编，逐项判定固定服务、征税章节的线路和外拨紧急系统的并发上限。并发数按该地点可拨 911 的通话计算。本入口限所问分机的 911 能力与现场一致。该项按本条 911 或 988 的原文判定。是否征款另核 10 月起 §2436(a)(28) 合并用 and 的分歧及第 3 章的豁免。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41007.2.", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41007-2.html", "https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202320240SB889", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=GOV&sectionNum=53123.1.", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41020.html", "https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2437.html", "https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2436.html"],
  report ca41007_4 ``ca41007_4
    "SB 96 第 8 节于 2019-07-01 生效。2025 年本条购买定义适用全年。10 月起 18 CCR §2436(a)(21) 另规定预付移动零售交易的对价条件。"
    "按四种转移或交换事实逐案给出购买真值。两个附加事实分别记录有无条件及对价。预付移动零售交易另依 §41007.5 判断。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41007.4.", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41007-4.html", "https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=201920200SB96", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41007-5.html", "https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2436.html"],
  report ca41008 ``ca41008
    "第 443 章增订，2025 为平年。§41020(a) 的计费另涵盖不足整月的订用。"
    "校验 2025 年 12 个日历月的真实首末日。跨月、部分月和无效日期均不构成一个整月。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41008.", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41008.html", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41020.html"],
  report ca41010 ``ca41010
    "SB 824 第 43 节重订，2022-01-01 生效。2025 年依 PUC §233 和账单地址判定。"
    "按 PUC §233 所列设施及其余不动产、定着物和动产的通信关系、是否存在账单地址及其疆界位置，判断本编州内接入线路。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41010.", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41010.html", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=PUC&sectionNum=233.", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41005.html", "https://cdtfa.ca.gov/lawguides/vol4/etusr/etusr-reg2436.html"],
  report ca41012 ``ca41012
    "第 443 章增订。2025 年本定义亦用于 §41046(a)(2) 连接公共电话的线路豁免。"
    "对投币、供给者和公众可及性的全部组合判定公共电话。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41012.", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41012.html", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41046.html"],
  report ca41013 ``ca41013
    "AB 988 第 7 节于 2022-09-29 生效。2023-01-01 起本编单复数均指两项分别征收的州税，延续至 2025。"
    "核对任意候选清单是否恰好列全 911 和 988 两项独立州税。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=41013.", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41013.html", "https://leginfo.legislature.ca.gov/faces/billNavClient.xhtml?bill_id=202120220AB988", "https://cdtfa.ca.gov/lawguides/vol4/etusl/etusl-41022.html"],
  report ca5704 ``ca5704
    "1971 年第 1759 章印页 3799。本条保留至 2025 赛马税年度。"
    "给定某人与赛马的关系及估税员是否请求，判断是否按马主对待，以及有无提供马主或代理人姓名和地址的义务。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5704.", "https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1971/71Vol2.PDF#page=1209", "https://www.boe.ca.gov/proptaxes/pdf/rules/Rule1045.pdf"],
  report ca5706 ``ca5706
    "1972 年第 665 章印页 1226。§5721 自 1973 年逐公历年课税，2025 年适用本条。"
    "固定 2025 年年税，返回本年含两端的日期范围。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5706.", "https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1972/72Vol1_Chapters.pdf#page=1224"],
  report ca5707 ``ca5707
    "1972 年第 665 章印页 1227。§5721 自 1973 年逐公历年课税，2025 年适用本条。"
    "固定 2025 年年税，返回 2024 年 1 月 1 日至 12 月 31 日。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5707.", "https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1972/72Vol1_Chapters.pdf#page=1225"],
  report ca5719 ``ca5719
    "1971 年第 1759 章印页 3800。本条保留至 2025 赛马税年度。"
    "给定幼驹已存活的完整日数，三天本身计入。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5719.", "https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1971/71Vol2.PDF#page=1210"],
  report ca5720_6 ``ca5720_6
    "1972 年第 665 章印页 1228。§5721 自 1973 年逐公历年课税，2025 年适用本条。"
    "给定年初通常圈养处与马主住所，判定税务归属加州哪个县或州外。圈养处为空表示确实没有这种地点。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5720.6.", "https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1972/72Vol1_Chapters.pdf#page=1226"],
  report ca5720 ``ca5720
    "1971 年第 1759 章印页 3800。本条保留至 2025 赛马税年度。"
    "逐笔核收费人、交配目的与金额，以美分返回符合定义的收费。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5720.", "https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1971/71Vol2.PDF#page=1210"],
  report ca5761 ``ca5761
    "1972 年第 665 章印页 1229。§5721 自 1973 年逐公历年课税，2025 年适用本条。"
    "仅对本编年税，根据圈养处与住所计算核定兼到期时点及收税县。州外地点无加州收税县。单匹是否负税及金额另见 §§5721–5722。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5761.", "https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1972/72Vol1_Chapters.pdf#page=1227", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5720.6."],
  report ca5768 ``ca5768
    "1972 年第 665 章印页 1231。§5721 自 1973 年逐公历年课税，2025 年适用本条。"
    "对该类赛马马主逐笔 2025 年税计算五周年，并按请求、提供地点、副本真伪与完整性判断出示义务和履行状态。同一记录涉及其他年度的期限分别计算。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5768.", "https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1972/72Vol1_Chapters.pdf#page=1229", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5761."],
  report ca5781 ``ca5781
    "1971 年第 1759 章印页 3803。本条保留至 2025 赛马税年度。"
    "列出本条赋予州平税委员会的三项法定义务及必要性、合理性限制。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5781.", "https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1971/71Vol2.PDF#page=1213", "https://www.boe.ca.gov/proptaxes/pdf/rules/Rule1045.pdf"],
  report ca5783 ``ca5783
    "1983 年第 1281 章 §35 将分配条号改为 §5790，印页 5095。2025 年依新号分配。"
    "以统一县名逐项比较收表县、报表注明的归属县和已付美分数，判断是否连同报表副本划款及其目的地、金额。"
    ["https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5783.", "https://clerk.assembly.ca.gov/sites/clerk.assembly.ca.gov/files/archive/Statutes/1983/83Vol3.PDF#page=1695", "https://leginfo.legislature.ca.gov/faces/codes_displaySection.xhtml?lawCode=RTC&sectionNum=5790."]]

def reports : List Report := [reports0, reports1, reports2].flatten

def theorems : List String := [
  "TaxLaw.ReviewedTexts.us7806Authority",
  "TaxLaw.ReviewedTexts.ca16Modals",
  "TaxLaw.ReviewedCalifornia.reviewed6005",
  "TaxLaw.ReviewedCalifornia.reviewed6013",
  "TaxLaw.ReviewedCalifornia.reviewed6016",
  "TaxLaw.ReviewedCalifornia.reviewed6017",
  "TaxLaw.ReviewedCalifornia.federal_land_uses_same_boundary",
  "TaxLaw.ReviewedCalifornia.reviewed13303",
  "TaxLaw.TextReading.effect_iff",
  "TaxLaw.TextReading.branches",
  "TaxLaw.TextReading.read_references"] ++ reports.map (·.lemma)

end TaxLaw.ReviewedTexts
