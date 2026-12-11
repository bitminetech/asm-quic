import Requirements.QuicRoomARM64Equal
import Requirements.QuicRoomRISCV64Equal
import Requirements.QuicRoomX86_64Equal

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "usage: CheckRoomImages IMAGE_DIR")
  for (isa, expected) in
      [("arm64", Quic.Room.ARM64.imageBytes),
       ("riscv64", Quic.Room.RISCV64.byteImage),
       ("x86_64", Quic.Room.X86_64.byteImage)] do
    let image ← IO.FS.readBinFile (root ++ "/" ++ isa ++ ".bin")
    unless image.data.toList == expected do
      throw (IO.userError s!"{isa} sealed image differs from the Lean model")
    IO.println s!"{isa}: {expected.length} sealed bytes match Lean"
