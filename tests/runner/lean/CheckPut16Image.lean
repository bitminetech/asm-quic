import Requirements.QuicPut16ARM64Equal

/-- Compare the externally pinned image with the independently loaded Lean
statement. ELF extraction and runtime loading remain separate trust boundaries. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: CheckPut16Image IMAGE")
  let actual ← IO.FS.readBinFile path
  unless actual.data.toList == Quic.Put16.ARM64.imageBytes do
    throw (IO.userError "external image differs from the expected Lean program")
  IO.println "PASS external image equals the expected Lean program"
