import Expected.QuicCertMessageARM64
import Expected.QuicCertMessageX86_64
import Expected.QuicCertMessageRISCV64

open Quic.CertMessage
open Quic.Put24.Contract (Profile)

def main : IO Unit := do
  let arm := (ARM64.words.flatMap Arm64.Program.wordToBytesLE).map UInt8.ofBitVec
  IO.FS.writeBinFile "arm64.bin" ⟨arm.toArray⟩
  IO.FS.writeBinFile "x86_64.bin" ⟨X86_64.image.toArray⟩
  IO.FS.writeBinFile "riscv64.bin" ⟨RISCV64.image.toArray⟩
  let profiles : List (String × Profile) :=
    [("linux-arm64", .linuxArm), ("macos-arm64", .macosArm), ("windows-arm64", .windowsArm),
     ("linux-x86_64", .linuxX86), ("macos-x86_64", .macosX86), ("windows-x86_64", .windowsX86),
     ("linux-riscv64", .linuxRV)]
  let rows := profiles.map fun (name, p) =>
    String.intercalate " " (name :: (toString (linkedEntry p).toNat) ::
      (linkedCalls p).map (fun a => toString a.toNat))
  IO.FS.writeFile "linked.txt" (String.intercalate "\n" rows ++ "\n")
