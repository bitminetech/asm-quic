import Expected.QuicDerSigGetLinked

open Quic.DerSigGet
open Quic.DerIntGet (address)
open Quic.Put24.Contract (Profile)

def main : IO Unit := do
  let profiles : List (String × Profile × List UInt8) := [
    ("linux-x86_64", .linuxX86, imageX86_64),
    ("windows-x86_64", .windowsX86, imageX86_64),
    ("macos-x86_64", .macosX86, imageX86_64),
    ("linux-arm64", .linuxArm, imageARM64),
    ("windows-arm64", .windowsArm, imageARM64),
    ("macos-arm64", .macosArm, imageARM64),
    ("linux-riscv64", .linuxRV, imageRISCV64)]
  for (name, profile, image) in profiles do
    let [a, b, c] := linkedCalls profile
      | throw (IO.userError s!"Unexpected caller count for {name}")
    let [r, s] := integerSites profile
      | throw (IO.userError s!"Unexpected callee count for {name}")
    let entry := linkedEntry profile
    IO.println s!"{name} {entry.toNat} {(integerEntry profile).toNat} {a.toNat} {b.toNat} {c.toNat} {(address entry r).toNat} {(address entry s).toNat}"
    IO.FS.writeBinFile s!"{name}.bin" ⟨image.toArray⟩
