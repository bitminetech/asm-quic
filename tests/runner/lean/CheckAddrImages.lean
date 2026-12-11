import Requirements.QuicCheckAddrARM64Equal
import Requirements.QuicCheckAddrRISCV64Equal
import Requirements.QuicCheckAddrX86_64Equal

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "usage: CheckAddrImages IMAGE_DIR")
  for (isa, expected) in
      [("arm64", Quic.CheckAddr.ARM64.imageBytes),
       ("riscv64", Quic.CheckAddr.RISCV64.byteImage),
       ("x86_64", Quic.CheckAddr.X86_64.byteImage)] do
    let image ← IO.FS.readBinFile (root ++ "/" ++ isa ++ ".bin")
    unless image.data.toList == expected do
      throw (IO.userError s!"{isa} sealed image differs from the Lean model")
    IO.println s!"{isa}: {expected.length} sealed bytes match Lean"
