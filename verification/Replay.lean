import LeanChecker
/- Dispatch only a local project module chosen by the fixed manifest.
   Run in a separate single-threaded process for each module. -/
#eval show IO Unit from do
  let some name ← IO.getEnv "LEAN_SUBJECT" | throw (IO.userError "no proof module")
  IO.println s!"start replay {name}"
  replayFromImports name.toName
  IO.println s!"passed replay {name}"
