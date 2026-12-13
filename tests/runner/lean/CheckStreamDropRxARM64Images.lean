import Expected.QuicStreamDropRxARM64

def main (args : List String) : IO Unit := do
  let dir :: profiles := args | throw (IO.userError "missing trusted artifact directory")
  for profile in profiles do
    let images := [
      ("quic-stream-drop-rx-images-3050f92", Quic.StreamDropRx.Registered.armImage),
      ("quic-heap-free-images-3050f92", Quic.HeapFree.ARM64.image)]
    for (subdir, expected) in images do
      let path := s!"{dir}/{subdir}/{profile}.bin"
      let actual ← IO.FS.readBinFile path
      unless actual.data == expected.toArray do
        throw (IO.userError s!"image mismatch: {path}")
      IO.println s!"PASS {profile} {subdir}: all {expected.length} linked bytes match"
