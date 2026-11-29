/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import HyperbolicSchlafli
import Lean

/-!
# CheckDecls

Module `CheckDecls` of `HyperbolicSchlafli`.
-/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let path : System.FilePath := "blueprint/lean_decls"
  if !(← path.pathExists) then
    IO.println "Файл blueprint/lean_decls не найден. Сначала выполните `leanblueprint web`."
    return
  let content ← IO.FS.readFile path
  let rawLines := content.splitOn "\n"
  let cleaned := rawLines.map fun s =>
    ((s.replace "\r" "").replace "\t" "").replace " " ""
  let decls := cleaned.filter fun s => !s.isEmpty
  let mut missing : Array String := #[]
  let mut withSorry : Array String := #[]
  for d in decls do
    let name := d.toName
    match env.find? name with
    | none => missing := missing.push d
    | some _ =>
      let axioms ← collectAxioms name
      if axioms.contains ``sorryAx then
        withSorry := withSorry.push d
  IO.println s!"Проверено деклараций: {decls.length}"
  if !missing.isEmpty then
    IO.println s!"НЕ НАЙДЕНЫ ({missing.size}):"
    for m in missing do
      IO.println s!"  - {m}"
    throwError "Некоторые декларации из blueprint/lean_decls отсутствуют в Lean!"
  else
    IO.println "Все декларации из blueprint существуют."
  IO.println s!"Пока содержат sorry ({withSorry.size}):"
  for s in withSorry do
    IO.println s!"  - {s}"
