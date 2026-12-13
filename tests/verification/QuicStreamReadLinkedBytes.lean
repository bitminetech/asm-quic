import Expected.QuicStreamReadARM64
import Expected.QuicStreamReadX86_64
import Expected.QuicStreamReadRISCV64

open Quic.StreamRead
open Quic.Put24.Contract (Profile)

def main : IO Unit := do
  let arm := (ARM64.machine .linux).image
  let x86 := (X86_64.machine .linux).image
  let rv := RISCV64.machine.image
  IO.FS.writeBinFile "stream-read-arm64.bin" ⟨arm.toArray⟩
  IO.FS.writeBinFile "stream-read-x86_64.bin" ⟨x86.toArray⟩
  IO.FS.writeBinFile "stream-read-riscv64.bin" ⟨rv.toArray⟩
  IO.FS.writeBinFile "stream-read-riscv64-fetch.bin"
    ⟨(RISCV64.fetchBytes.map UInt8.ofBitVec).toArray⟩
  for (name, profile) in [
      ("linux-arm64", Profile.linuxArm), ("macos-arm64", .macosArm), ("windows-arm64", .windowsArm),
      ("linux-x86_64", .linuxX86), ("macos-x86_64", .macosX86), ("windows-x86_64", .windowsX86),
      ("linux-riscv64", .linuxRV)] do
    IO.println s!"{name} {(linkedEntry profile).toNat} {(linkedCall profile).toNat} {profile.callLength}"
