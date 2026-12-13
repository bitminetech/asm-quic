import Expected.QuicAppendInARM64
import Expected.QuicAppendInX86_64
import Expected.QuicAppendInRISCV64

open Quic.AppendIn Quic.Put24.Contract
open Quic.TlsAppend (linkedCalls)

def main : IO Unit := do
  let profiles : List (String × Profile) :=
    [("linux-arm64", .linuxArm), ("macos-arm64", .macosArm), ("windows-arm64", .windowsArm),
     ("linux-x86_64", .linuxX86), ("macos-x86_64", .macosX86), ("windows-x86_64", .windowsX86),
     ("linux-riscv64", .linuxRV)]
  for (name, profile) in profiles do
    let (head, leaf) := match profile with
      | .linuxArm =>
        ((Arm64.Program.wordToBytesLE ARM64.tailWord).map UInt8.ofBitVec,
         (Quic.TlsAppend.ARM64.registered .linux).image)
      | .macosArm =>
        ((Arm64.Program.wordToBytesLE ARM64.tailWord).map UInt8.ofBitVec,
         (Quic.TlsAppend.ARM64.registered .macos).image)
      | .windowsArm =>
        ((Arm64.Program.wordToBytesLE ARM64.tailWord).map UInt8.ofBitVec,
         (Quic.TlsAppend.ARM64.registered .windows).image)
      | .linuxX86 => (tailBytes profile, (Quic.TlsAppend.X86_64.registered .linux).image)
      | .macosX86 => (tailBytes profile, (Quic.TlsAppend.X86_64.registered .macos).image)
      | .windowsX86 => (tailBytes profile, (Quic.TlsAppend.X86_64.registered .windows).image)
      | .linuxRV =>
        ([(RISCV64.lowHalf.truncate 8), (RISCV64.lowHalf >>> 8).truncate 8,
          (RISCV64.highHalf.truncate 8), (RISCV64.highHalf >>> 8).truncate 8].map UInt8.ofBitVec,
         Quic.TlsAppend.RISCV64.registered.image)
    unless head == tailBytes profile do
      throw (IO.userError "model fetch bytes differ from the registered tail image")
    IO.FS.writeBinFile (name ++ "-wrapper.bin") ⟨head.toArray⟩
    IO.FS.writeBinFile (name ++ "-leaf.bin") ⟨leaf.toArray⟩
    let calls := otherLeafCall profile :: incomingCalls profile
    unless calls == linkedCalls profile do
      throw (IO.userError "the aligned callee registration has different continuations")
    let sites := linkedWrapper profile :: linkedLeaf profile :: calls
    IO.println (String.intercalate " " (name :: sites.map (toString ∘ BitVec.toNat)))
