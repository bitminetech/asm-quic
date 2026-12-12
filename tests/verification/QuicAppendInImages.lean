import Expected.QuicAppendInARM64
import Expected.QuicAppendInX86_64
import Expected.QuicAppendInRISCV64

open Quic.AppendIn Quic.Put24.Contract

def main : IO Unit := do
  let profiles : List (String × Profile) :=
    [("linux-arm64", .linuxArm), ("macos-arm64", .macosArm), ("windows-arm64", .windowsArm),
     ("linux-x86_64", .linuxX86), ("macos-x86_64", .macosX86), ("windows-x86_64", .windowsX86),
     ("linux-riscv64", .linuxRV)]
  for (name, profile) in profiles do
    let (head, leaf) := match profile with
      | .linuxArm | .macosArm | .windowsArm =>
        ((Arm64.Program.wordToBytesLE ARM64.tailWord).map UInt8.ofBitVec,
         (Leaf.ARM64.words.flatMap Arm64.Program.wordToBytesLE).map UInt8.ofBitVec)
      | .linuxX86 | .macosX86 | .windowsX86 => (tailBytes profile, Leaf.X86_64.image)
      | .linuxRV =>
        ([(RISCV64.lowHalf.truncate 8), (RISCV64.lowHalf >>> 8).truncate 8,
          (RISCV64.highHalf.truncate 8), (RISCV64.highHalf >>> 8).truncate 8].map UInt8.ofBitVec,
         Leaf.RISCV64.bytes.map UInt8.ofBitVec)
    unless head == tailBytes profile do
      throw (IO.userError "model fetch bytes differ from the registered tail image")
    IO.FS.writeBinFile (name ++ "-wrapper.bin") ⟨head.toArray⟩
    IO.FS.writeBinFile (name ++ "-leaf.bin") ⟨leaf.toArray⟩
    let sites := linkedWrapper profile :: linkedLeaf profile :: otherLeafCall profile :: incomingCalls profile
    IO.println (String.intercalate " " (name :: sites.map (toString ∘ BitVec.toNat)))
