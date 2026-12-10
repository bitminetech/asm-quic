import Requirements.QuicRecordAtARM64Equal
import Requirements.QuicRecordAtRISCV64Equal
import Requirements.QuicRecordAtX86_64Equal

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "usage: CheckRecordAtImages IMAGE_DIR")
  for (isa, expected) in
      [("arm64", Quic.RecordAt.ARM64.imageBytes),
       ("riscv64", Quic.RecordAt.RISCV64.bytes),
       ("x86_64", Quic.RecordAt.X86_64.byteImage)] do
    let image ← IO.FS.readBinFile (root ++ "/" ++ isa ++ ".bin")
    unless image.data.toList == expected do
      throw (IO.userError s!"{isa} sealed image differs from the Lean model")
    IO.println s!"{isa}: {expected.length} sealed bytes match Lean"
