import Schrijver
import Lean

/-!
# Project-wide axiom audit

In the extracted directory, run `lake build Schrijver`, then
`lake env lean Schrijver_Trust_Audit.lean > inspection.jsonl`.
A zero exit status and the final summary line are both required.

This script reads the declarations loaded from the local project, including
private and generated declarations. It checks axiom dependencies through
Lean's own collector. It adds no assumptions to the mathematical development.
The generated runtime definitions named _unsafe_rec are recorded separately.
Any reference to them from a non-runtime project declaration fails the check.

Each row is a JSON array of module, name, kind, first line, last line, local
references from type, local references from body, family, body availability,
axioms, and runtime flag. The last row gives counts for the entire project.
The report is for inspection. Lean's kernel and leanchecker verify the proofs.
-/

open Lean
namespace SchrijverTrustAudit

private def expected : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .ctorInfo _ => "constructor"
  | .inductInfo _ => "inductive"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private def runtimeName : Name → Bool
  | .str _ "_unsafe_rec" => true
  | _ => false

set_option maxHeartbeats 0 in
#eval show CoreM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut seen : Std.HashSet Name := {}
  let mut projectModules := 0
  let mut theoremCount := 0
  let mut runtime : Std.HashSet Name := {}
  let mut names := #[]
  for i in [:mods.size] do
    if !(`Schrijver).isPrefixOf mods[i]! then continue
    projectModules := projectModules + 1
    for ci in env.header.moduleData[i]!.constants do
      if ci.isUnsafe || ci.isPartial then
        unless (kind ci == "definition" && runtimeName ci.name) do
          throwError "Unexpected runtime declaration {ci.name}"
        runtime := runtime.insert ci.name
      if kind ci == "axiom" then
        throwError "Unexpected local declaration {ci.name} in {mods[i]!}"
      if ci.isTheorem && (ci.value? true).isNone then
        throwError "No proof body for {ci.name}"
      unless seen.contains ci.name do
        seen := seen.insert ci.name
        if ci.isTheorem then theoremCount := theoremCount + 1
      names := names.push (ci, mods[i]!)
  let mut found : Std.HashSet Name := {}
  let localRefs (e : Expr) := e.getUsedConstants.filter (seen.contains ·)
  let asStrings (a : Array Name) := toJson ((a.map (·.toString)).toList)
  for (ci, m) in names do
    let n := ci.name
    let k := kind ci
    let ranges ← findDeclarationRanges? n
    let lines := match ranges with
      | some r => (r.range.pos.line,r.range.endPos.line)
      | none => (0,0)
    let body := ci.value? true
    let typ := localRefs ci.type
    let calls := match body with
      | some e => localRefs e
      | none => #[]
    let family := (ci.all.filter (fun x => x != ci.name && seen.contains x)).toArray
    if !runtime.contains n then
      for a in typ ++ calls ++ family do
        if runtime.contains a then
          throwError "Safe declaration {n} refers to runtime definition {a}"
    unless ((env.setExporting false).find? n).isSome do
      throwError "Cannot inspect {n}"
    let axioms ← collectAxioms n
    for a in axioms do
      unless expected.contains a do
        throwError "Unexpected axiom {a} used by {n}"
    let allowed := expected.filter fun a => axioms.contains a
    if #[`Schrijver.schrijver_arcs, `Schrijver.schrijver, `Schrijver.conjectureB,
      `Schrijver.sharp_all, `Schrijver.equality_all].contains n then
      found := found.insert n
      unless allowed == expected do throwError "Unexpected axiom set at {n}"
    let row := Json.arr #[toJson m.toString, toJson n.toString, toJson k,
      toJson lines.1, toJson lines.2, asStrings typ, asStrings calls, asStrings family,
      toJson body.isSome, asStrings allowed, toJson (runtime.contains n)]
    IO.println row.compress
  unless found.size == 5 do throwError "Required theorem entry point missing"
  let summary := Json.mkObj [("completed",toJson true),("modules",toJson projectModules),
    ("localConstants",toJson seen.size),("theoremConstants",toJson theoremCount),
    ("declarationRecords",toJson names.size),("runtimeDefinitions",toJson runtime.size),
    ("allowedAxioms",asStrings expected)]
  IO.println summary.compress

end SchrijverTrustAudit
