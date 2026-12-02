import AgeExamples
import FirstProof
import Registered
import Required
import Incorporated
import ClauseChecks
import Amendments
import ReplayAll
import BookChecks
import ReviewChecks
import StatutoryChecks
import TaxLaw.SectionReviews
import TaxLaw.StatutorySources
import TaxLaw.StatutoryExperiment
import Lean

/-! Check definitions as well as theorems. In particular, Registered embeds
    proofs as structure fields. Extract types directly from the elaborated
    environment. This is separate from leanchecker --fresh. -/
open Lean Meta Elab Command
set_option pp.funBinderTypes true
set_option pp.maxSteps 100000
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace RulesInspect
-- Read the elaborated expressions at the leaves. Pretty printing
-- supplies navigation only. Kernel proofs live in SectionRule.
def prettyField (e : Expr) : MetaM Json := do
  let v ← Core.betaReduce e
  return .str ((← ppExpr v).pretty 100)

def inProject (n : Name) :=
  [`TaxLaw,`California,`TaxCode,`LegalProofs].any (fun root => root.isPrefixOf n)
def fields (d : Expr) : MetaM (Json × Array Name) := do
  let law ← whnf d
  unless law.isAppOfArity ``TaxLaw.Whole.Draft.mk 5 do throwError "Not a draft"
  let a := law.getAppArgs
  let spec ← whnf a[2]!
  unless spec.isAppOfArity ``TaxLaw.Whole.Specification.mk 7 do throwError "No predicates"
  let fields ← spec.getAppArgs.mapM prettyField
  let names := (spec.getUsedConstants.filter inProject)
  let row := #[toJson d.getAppFn.constName!.toString,toJson d.appArg!.constName!.toString] ++ fields
  return (.arr (row.push (toJson (names.map Name.toString))),names)

partial def readModels (node : Expr) (rows : Array (Json × Array Name) := #[]) : MetaM (Array (Json × Array Name)) := do
  let node ← whnf node
  if node.isAppOfArity ``TaxLaw.Whole.Registry.one 1 then
    return rows.push (← fields node.appArg!)
  unless node.isAppOfArity ``TaxLaw.Whole.Registry.fork 3 do throwError "Missing registry branch"
  let args := node.getAppArgs
  let some n := (← whnf args[0]!).rawNatLit? | throwError "Unresolved registry size"
  let expected := rows.size+n
  let rows ← readModels args[1]! rows
  unless rows.size == expected do throwError "Unexpected leaf sequence"
  readModels args[2]! rows
def locations (initial : Array Name) : MetaM (Array Json) := do
  let env ← getEnv
  let mut list := initial
  let mut done := ({} : Std.HashSet Name)
  let mut found := #[]
  while !list.isEmpty do
    let n := list.back!
    list := list.pop
    if done.contains n then continue
    done := done.insert n
    if !inProject n then continue
    let some m := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[m.toNat]!
    if !inProject mod then continue
    let decl ← getConstInfo n
    let some loc ← findDeclarationRanges? n | continue
    let info? := match decl with
      | .inductInfo i => some i.ctors
      | .defnInfo _ => some []
      | _ => none
    let some ctors := info? | continue
    if (← isProjectionFn n) then continue
    let mut used := decl.getUsedConstantsAsSet
    for c in ctors do
      used := used ++ (← getConstInfo c).getUsedConstantsAsSet
    let deps := used.toList.filter inProject
    for name in deps do list := list.push name
    found := found.push <| Json.arr #[toJson n.toString,toJson mod.toString,
      toJson loc.selectionRange.pos.line,toJson loc.range.endPos.line,toJson (deps.map Name.toString)]
  return found

def extract (root : Expr) : MetaM Json := do
  let rows ← readModels root
  let whereFound ← locations (rows.flatMap (·.2))
  return .arr #[.arr (rows.map (·.1)),.arr whereFound]
-- For each model and each branch, accept either a closed input with
-- an independent literal result, or a statement quantified over every input.
-- Inspect the types, including the exact decision function and projections.
def classify (env : Environment) (key : String) (side : TaxLaw.SectionRule.Branch) : CommandElabM String := do
  let (variants,branch) := match side with
    | .ordinary => (["ordinaryCase","noOrdinary","inactiveCase"],``TaxLaw.SectionRule.Branch.ordinary)
    | .special => (["specialCase","noSpecial"],``TaxLaw.SectionRule.Branch.special)
    | .outside => (["outsideCase","unconfirmedCase"],``TaxLaw.SectionRule.Branch.outside)
  let declaration := fun tag => Name.str (Name.str `ClauseChecks tag) key
  let [tag] := variants.filter (fun tag => env.contains (declaration tag))
    | throwError "Expected exactly one branch theorem for {key} among {variants}"
  let name := declaration tag
  let some proof := env.find? name | throwError "Missing branch theorem {name}"
  let decideCase := Name.str `ClauseChecks.run key
  let valid := match proof.type with
  | .app .. =>
    tag == "unconfirmedCase" &&
    proof.type.isAppOfArity ``ClauseChecks.Unconfirmed 3 &&
    proof.type.appArg!.isAppOfArity ``ClauseChecks.paired 5 &&
    proof.type.appArg!.appArg!.isConstOf decideCase
  | .letE _ _ value prop _ =>
    let a := prop.getAppArgs
    (tag == "ordinaryCase" || tag == "specialCase" || tag == "outsideCase") &&
    value.isAppOfArity decideCase 1 && prop.isAppOfArity ``And 2 &&
    a[0]!.isAppOfArity ``Eq 3 && a[1]!.isAppOfArity ``Eq 3 &&
    a[0]!.appArg!.isConstOf branch && !a[1]!.appArg!.hasLooseBVars &&
    a[0]!.getAppArgs[1]!.isAppOf ``TaxLaw.SectionRule.Finding.branch &&
    a[1]!.getAppArgs[1]!.isAppOf ``TaxLaw.SectionRule.Finding.effect &&
    a[0]!.getAppArgs[1]!.appArg!.isBVar && a[1]!.getAppArgs[1]!.appArg!.isBVar
  | .forallE _ _ prop _ =>
    let inactive := tag == "inactiveCase"
    (inactive || tag == "noSpecial" || tag == "noOrdinary") &&
    prop.isAppOfArity (if inactive then ``Eq else ``Ne) 3 &&
    prop.appArg!.isConstOf (if inactive then ``TaxLaw.SectionRule.Branch.outside else branch) &&
    prop.getAppArgs[1]!.isAppOf ``TaxLaw.SectionRule.Finding.branch &&
    prop.getAppArgs[1]!.appArg!.isAppOfArity decideCase 1 &&
    prop.getAppArgs[1]!.appArg!.appArg!.isBVar
  | _ => false
  unless proof.isTheorem && valid do throwError "Unexpected branch theorem type {name}"
  return tag

/-- Check the public command's output and the exact set of follow-up addresses,
    independently of the source generator and of the stated totals. -/
def checkFollowUps (sources : Std.HashMap String TaxLaw.StatutoryBasis.Entry)
    (modelled : Std.HashMap String (Array Bool)) :
    Except String (Array (String × List TaxLaw.StatutoryQuestion.Observation)) := do
  let roster := Required.usBody ++ Required.caBody
  let mut observations := #[]
  let mut outstanding := roster.foldl (fun (acc : Std.HashSet String) a => acc.insert a.key) {}
  let mut versions : Std.HashMap String String := {}
  for (version, sample) in TaxLaw.API.versionExamples do
    if versions.contains sample then throw s!"Duplicate version sample {sample}"
    unless outstanding.contains version do throw s!"Unexpected version {version}"
    outstanding := outstanding.erase version
    versions := versions.insert sample version
  unless outstanding.isEmpty do throw "Missing version samples"
  let mut remaining : Std.HashMap (String × Nat × Nat) (String × Nat × String) := {}
  for s in TaxLaw.ReviewCatalogue.sites do
    let addr := (s.address.version, s.address.position, s.address.claim)
    if remaining.contains addr then throw s!"Duplicate follow-up {s.name}"
    if s.sources.isEmpty || s.basis.isEmpty then throw s!"Missing authority at {s.name}"
    remaining := remaining.insert addr (s.sample, s.replay, s.message)
  for ((sample, req), index) in TaxLaw.API.samples.zipIdx do
    let some version := versions[sample]? | continue
    versions := versions.erase sample
    let rows ← TaxLaw.StatutoryExperiment.rows (← TaxLaw.API.evaluate req)
    let some source := sources[version]? | throw s!"No source evidence for {version}"
    let evidence ← source.review
    let comparison ← evidence.getObjVal? "comparison"
    let enacted := (← comparison.getObjValAs? String "method") == "chapteredRTC" ||
      (comparison.getObjVal? "changes").isOk
    if enacted && !modelled.contains version then
      throw s!"Missing reading for recent legislation at {version}"
    let old ← evidence.getObjVal? "originalModel"
    let questions ← evidence.getObjValAs? (List TaxLaw.StatutoryQuestion.Issue) "questions"
    let measured ← TaxLaw.StatutoryExperiment.results req rows questions
    observations := observations.push (version, measured)
    let mut instructions := #[]
    let mut pending := #[]
    for (row, i) in rows.toList.zipIdx do
      for (cell, j) in (← row.getArr?).toList.zipIdx do
        let .ok active := cell.getObjVal? "enacted" | continue
        let effect ← active.getObjVal? "effect"
        if (effect.getObjVal? "instruction").isOk then instructions := instructions.push (i,j)
        let .ok prompt := effect.getObjVal? "review" | continue
        pending := pending.push (i,j)
        let [(_, message)] := (← prompt.getObj?).toList | throw s!"Invalid review in {version}"
        let addr := (version,i,j)
        let some original := remaining[addr]? | throw s!"Missing follow-up {version}#{i}.{j}"
        unless original == (sample,index,← message.getStr?) do
          throw s!"Changed original judgment at {version}#{i}.{j}"
        remaining := remaining.erase addr
    unless source.positionCount == rows.size && (← old.getObjVal? "instruction") == toJson instructions &&
        (← old.getObjVal? "review") == toJson pending do
      throw s!"Stale original judgments at {version}"
  unless versions.isEmpty && remaining.isEmpty do
    throw s!"Unmatched versions ({versions.size}) or follow-ups ({remaining.size})"
  return observations

end RulesInspect
run_cmd do
  let sources := TaxLaw.StatutorySources.records.foldl
    (fun (s : Std.HashMap String TaxLaw.StatutoryBasis.Entry) row => s.insert row.anchor.key row) {}
  unless sources.size == Registered.positionIndex.length do throwError "Missing statutory source evidence"
  let env ← getEnv
  let mut wanted : Std.HashSet String := {}
  let fragments := Registered.fragments ++ ReviewChecks.fragments
  for item in fragments do
    for w in item.facts do wanted := wanted.insert w.label
  let names := TaxLaw.StatutoryCases.theorems ++ TaxLaw.ReviewedTexts.theorems ++
    TaxLaw.SectionReviews.theorems
  for label in names do
    if wanted.contains label then throwError "Duplicate statutory theorem {label}"
    wanted := wanted.insert label
  for report in TaxLaw.ReviewedTexts.reports do
    let name := report.lemma.toName
    let site := Name.str `TaxLaw.StatutoryCases report.anchor.key
    let some d := env.find? name | throwError "Missing text comparison {name}"
    unless d.isTheorem && d.type.isAppOfArity ``TaxLaw.TextReading.Confirms 3 &&
        d.type.getAppArgs[0]!.isConstOf site do
      throwError "Unrelated statutory reading {name}"
  let statutory := StatutoryChecks.assessments
  let roster := TaxLaw.StatutoryCases.sites.map (·.anchor)
  unless statutory.map (·.site.anchor) == roster do throwError "Incomplete statutory checks"
  let mut explained : Std.HashMap String (Array Bool) := {}
  for s in TaxLaw.StatutoryCases.sites do
    let key := s.anchor.key
    if explained.contains key then throwError "Duplicate statutory model {key}"
    explained := explained.insert key (s.paragraphs.map (fun p => !p.interpretation.trimAscii.isEmpty)).toArray
    unless wanted.contains s.lemma do throwError "Unknown statutory agreement {s.lemma}"
    if let some w := s.worksheet then
      if w.finding.trimAscii.isEmpty || w.lemmas.isEmpty then
        throwError "Empty worksheet comparison at {key}"
      for lemma in w.lemmas do
        unless wanted.contains lemma do throwError "Unknown worksheet proof {lemma} at {key}"
    let n := Name.str `StatutoryChecks key
    let some d := env.find? n | throwError "No section correspondence at {n}"
    unless d.isTheorem && d.type.isAppOf ``TaxLaw.StatutoryCheck.Checked do
      throwError "Invalid section correspondence at {n}"
  let observations ← match RulesInspect.checkFollowUps sources explained with
    | .ok xs => pure xs
    | .error msg => throwError "{msg}"
  let mut axioms : Std.HashSet Name := {}
  let mut checked := 0
  let mut entries := #[]
  let mut applications := #[]
  let mut references := #[]
  for (n,d) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless [`TaxLaw, `California, `TaxCode, `LegalProofs, `Registered, `Required, `ClauseChecks, `Matched, `Listed, `Negatives, `Amendments, `Incorporated, `ReplayAll, `BookChecks, `ReviewChecks, `StatutoryChecks, `AgeExamples, `FirstProof, `TeacherSplit].any
        (fun root => root.isPrefixOf m) do continue
    let deps ← collectAxioms n
    for ax in deps do
      unless [``Classical.choice, ``Quot.sound, ``propext].contains ax do
        throwError "{n} depends on {ax}"
      axioms := axioms.insert ax
    checked := checked + 1
    -- 'by decide' also emits helper proofs under the enclosing
    -- theorem's name. All declarations above need axiom checks.
    -- Only direct children of Registered name public applications.
    -- Non-routing theorems such as referencesAsPrinted also start
    -- with "ref". Check the actual type of each citation proof.
    if n.getPrefix == `Registered && d.isTheorem && d.type.isAppOf ``TaxLaw.Priority.Routed then
      references := references.push n.toString
    if n.getPrefix == `Registered && n.toString.startsWith "Registered.applied_" then
      unless d.isTheorem do throwError "{n} is not a source-specific theorem"
      let tp ← liftTermElabM <| Meta.ppExpr d.type
      applications := applications.push (n.toString, (tp.pretty 95))
    unless wanted.contains n.toString do continue
    unless d.isTheorem do throwError "{n} must be a theorem"
    let tp ← liftTermElabM <| Meta.ppExpr d.type
    entries := entries.push <| Json.arr #[toJson n.toString, toJson m.toString,
      toJson (tp.pretty 95), toJson (deps.map toString)]
  unless entries.size == wanted.size do throwError "Missing named theorem"
  for s in TaxLaw.ReviewCatalogue.sites do
    let key := s!"{s.address.version}#{s.address.position}.{s.address.claim}"
    let n := Name.str `ReviewChecks key
    let some proof := env.find? n | throwError "Missing follow-up theorem {n}"
    unless proof.isTheorem && proof.type.isAppOf ``ReviewChecks.Corresponds do
      throwError "The follow-up and original decision are not linked at {n}"
    unless wanted.contains s.lemma do throwError "Unregistered follow-up rule at {n}"
  let items := fragments.map fun f =>
    Json.arr #[toJson f.topic, toJson f.year, toJson f.anchors, toJson (f.facts.map (·.label))]
  let excluded := Negatives.rows.map fun q =>
    Json.arr #[toJson q.source, toJson q.target, toJson q.words, toJson q.rule.condition, toJson q.rule.unlessText]
  let dated := Amendments.rows.map fun r =>
    let t := r.timing
    Json.arr #[toJson r.anchor, toJson r.authority, toJson t.test.event, toJson t.test.side,
      toJson t.printedStamp, toJson [t.before, t.current, t.next]]
  let adoptions := Incorporated.adoptions.map fun a =>
    Json.arr #[toJson a.source.key, toJson a.source.digest, toJson a.regime,
      toJson a.words, toJson a.rule.reference.print, toJson (TaxLaw.Incorporation.specified 2025 a.rule.express2015)]
  let overlaps := Incorporated.overlaps.map fun p =>
    Json.arr #[toJson p.regime, toJson p.base.source.key, toJson p.denial.source.key,
      toJson p.denial.target.key, toJson p.address]
  let proposals := Incorporated.proposals.map fun p =>
    Json.arr #[toJson p.version.key, toJson p.version.digest, toJson p.law.regime, toJson p.operativeBody]
  let t := Incorporated.transition
  let tcja := [Json.arr #[toJson t.source.key, toJson t.source.digest, toJson t.origin, toJson t.words]]
  let dual := Incorporated.dual.map fun p =>
    Json.arr #[toJson p.version.key, toJson p.version.digest, toJson p.payer,
      toJson p.second.digest, toJson p.operativeBody]
  let levies := Incorporated.levies.map fun p =>
    Json.arr #[toJson p.version.key, toJson p.version.digest, toJson p.phc, toJson p.bar.source.key,
      toJson p.operativeBody]
  let stateTexts := Incorporated.stateTexts.map fun p =>
    Json.arr #[toJson p.version.key, toJson p.version.digest, toJson p.operativeBody]
  let tables := Incorporated.tableLaws.map fun p =>
    Json.arr #[toJson p.version.key, toJson p.version.digest, toJson p.operativeBody]
  let charges := Incorporated.charges.map fun p =>
    Json.arr #[toJson p.version.key, toJson p.version.digest, toJson p.operativeBody]
  let blocks := Incorporated.blocks.map fun p =>
    Json.arr #[toJson p.version.key, toJson p.version.digest, toJson p.regime, toJson p.operativeBody]
  let articles := Incorporated.articles.map fun p =>
    Json.arr #[toJson p.version.key, toJson p.version.digest, toJson p.source.ref, toJson p.body]
  let states : List (Option Bool) := [none, some true, some false]
  let mut verdicts : Array String := #[]
  for a in states do
    for b in states do
      for c in states do
        for d in states do
          verdicts := verdicts.push <| match TaxLaw.Exclusion.decideEffect a b c d with
            | .excludedHere => "excludedHere"
            | .noInference => "noInference"
            | .unresolved => "unresolved"
  let sectionReviews := TaxLaw.SectionReviews.entries
  let mut reviewed : Std.HashSet String := {}
  for r in sectionReviews do
    unless roster.contains r.id && !reviewed.contains r.id.key do
      throwError "Unknown or duplicated independent review at {r.id.key}"
    reviewed := reviewed.insert r.id.key
    unless r.digest.length == 64 && !r.opinion.reading.trimAscii.isEmpty &&
        !r.opinion.analyst.trimAscii.isEmpty && !r.opinion.comparison.trimAscii.isEmpty &&
        !r.opinion.lemmas.isEmpty && r.site.documented do
      throwError "Incomplete independent review at {r.id.key}"
    for lemma in r.site.lemma :: r.opinion.lemmas do
      unless wanted.contains lemma do throwError "Missing reviewed theorem {lemma}"
    let request := r.site.input r.site.rule.sample
    let .ok result := TaxLaw.SectionReviews.evaluate request false
      | throwError "Invalid facts in independent review at {r.id.key}"
    unless result == r.site.calculate r.site.rule.sample false do
      throwError "Different public result at {r.id.key}"
  let mut followUps : Std.HashSet String := {}
  for s in TaxLaw.ReviewQuestions.sites do
    let some review := TaxLaw.SectionReviews.lookup s.anchor.key
      | throwError "Missing parent review at {s.anchor.key}"
    unless review.id == s.anchor && review.opinion.lemmas.contains s.lemma &&
        !followUps.contains s.anchor.key do
      throwError "Unmatched or duplicate review question at {s.anchor.key}"
    followUps := followUps.insert s.anchor.key
    let request := s.input s.rule.sample
    let .ok proof := TaxLaw.SectionReviews.evaluate request true
      | throwError "Invalid review question at {s.anchor.key}"
    unless proof == s.calculate s.rule.sample true do
      throwError "Different public witness at {s.anchor.key}"
  for e in TaxLaw.SectionReviews.endorsements do
    unless sectionReviews.any (e.matches ·) do
      throwError "Stale endorsement for {e.version.key}"
  let signed := TaxLaw.SectionReviews.certificates
  let closed := Required.records.filter (fun k => TaxLaw.Whole.approved signed k 2025)
  let teacherStudy := Json.mkObj <| [899,900].map fun h =>
    (toString h, toJson ((List.range 601).map (TaxLaw.TeacherSplit.actual h)))
  let rows := Registered.positionIndex.map fun p =>
    let k := p.model.sectionVersion
    let marked := p.links.map fun a =>
      let snippet := a.fragment.map fun s => Json.mkObj
        [("start", toJson s.before.length), ("stop", toJson (s.before.length+s.printed.length)),
         ("piece", toJson s.piece), ("yearsIfCalendar", toJson s.years)]
      let group := a.enumerated.map fun s => Json.mkObj
        [("cue", toJson s.cue), ("words", toJson s.cue.heading), ("bridge", toJson s.cue.connector),
         ("op", toJson s.op), ("expected", toJson (s.indices a.start))]
      Json.arr #[toJson a.start, toJson a.stop, toJson a.kind, toJson a.evidence.label, toJson (snippet <|> group)]
    Json.arr #[toJson k.key,toJson k.digest,toJson p.model.year,toJson p.body.length,
      toJson (TaxLaw.Paragraphs.allLinked p),toJson marked]
  let mut classifications := #[]
  let mut unconfirmed : Std.HashSet String := {}
  for d in Incorporated.drafts do
    let n := Name.str `ClauseChecks d.sectionVersion.key
    let some proof := env.find? n | throwError "Missing version theorem {n}"
    unless proof.isTheorem && proof.type.isAppOf ``TaxLaw.SectionRule.forVersion do
      throwError "Not a version theorem {n}"
    let name := Name.str `ClauseChecks.run d.sectionVersion.key
    let some computation := env.find? name | throwError "Missing executable reading {name}"
    let .forallE _ _ result _ := computation.type | throwError "Missing facts {name}"
    unless result.isAppOfArity ``TaxLaw.SectionRule.Finding 5 &&
        result.getAppArgs.extract 0 4 == proof.type.getAppArgs && result.appArg!.isBVar do
      throwError "The decision and its version theorem disagree {name}"
    let ordinary ← RulesInspect.classify env d.sectionVersion.key .ordinary
    let special ← RulesInspect.classify env d.sectionVersion.key .special
    let outside ← RulesInspect.classify env d.sectionVersion.key .outside
    if outside == "unconfirmedCase" then unconfirmed := unconfirmed.insert d.sectionVersion.key
    classifications := classifications.push (d.sectionVersion.key,ordinary,special,outside)
  let mut boundCitations := 0
  for p in Registered.positionIndex do
    let a := p.model.sectionVersion
    let some entry := sources[a.key]? | throwError "Missing source evidence for {a.key}"
    match entry.validate a p.body.toArray (unconfirmed.contains a.key) sources (explained.getD a.key #[]) with
    | .error msg => throwError "{msg}"
    | .ok n => boundCitations := boundCitations + n
  let shown ← liftTermElabM <| RulesInspect.extract (mkConst ``Incorporated.registry)
  let audit := Json.mkObj [
    ("executableBranches",toJson Incorporated.drafts.length),
    ("branchClassifications", toJson classifications),
    ("typedModels",shown),
    ("positions",toJson rows),
    ("purposes", toJson Registered.headings),
    ("localReadings", toJson Registered.localReadings),
    ("additionalQueries",toJson Registered.additionalQueries),
    ("versionExamples",toJson TaxLaw.API.versionExamples),
    ("reviewLiterals",toJson ReviewChecks.literals),
    ("orderedReadings",toJson ([
      ("Registered.everyOrderedParagraph", Registered.detailedVersions),
      ("Registered.everyHouseholdParagraph", Registered.householdVersions)] ++ Registered.paragraphGroups)),
    ("consequences",toJson Registered.conditions),
    ("applications",toJson applications),
    ("references",toJson references),
    ("teacherStudy", teacherStudy),
    ("groups", toJson (Registered.groups.map fun (name, ks) =>
      Json.arr #[toJson name,toJson ks,toJson (TaxLaw.Whole.allModelled ks Incorporated.drafts 2025)])),
    ("bodies", toJson (Required.usBody ++ Required.caBody)),
    ("statutoryLiterals", toJson StatutoryChecks.literals),
    ("boundCitations", toJson boundCitations),
    ("observations", toJson observations),
    ("scopedRegister", toJson (TaxLaw.StatutoryCheck.register statutory 2025)),
    ("assessmentTheorems", toJson names),
    ("textComparisons", toJson TaxLaw.ReviewedTexts.reports),
    ("sectionReviews", toJson (sectionReviews.map (·.describe))),
    ("worksheets", toJson (TaxLaw.StatutoryCases.sites.filterMap
      (fun s => s.worksheet.map (s.anchor.key, ·)))),
    ("records", toJson Required.records), ("closed", toJson closed),
    ("drafts", toJson (Incorporated.drafts.map (fun d => (d.sectionVersion, d.year)))),
    ("allModelled", toJson (TaxLaw.Whole.allModelled Required.records Incorporated.drafts 2025)),
    ("complete", toJson (TaxLaw.Whole.complete Required.records signed 2025)),
    ("excluded", toJson excluded),
    ("dates", toJson dated),
    ("incorporated", toJson [adoptions,overlaps,proposals,tcja,dual,levies,stateTexts,tables,charges,blocks,articles]),
    ("verdicts", toJson verdicts),
    ("declarations", toJson checked),
    ("axioms", toJson (axioms.toList.map toString)),
    ("entries", toJson entries), ("registered", toJson items)]
  logInfo m!"{audit.compress}"
