import Expected.QuicCryptoUnackedLinked

open Quic.CryptoUnacked
open Quic.Put24.Contract (Profile)

def profiles : List (String × Profile) :=
  [("linux-arm64", .linuxArm), ("macos-arm64", .macosArm), ("windows-arm64", .windowsArm),
   ("linux-x86_64", .linuxX86), ("macos-x86_64", .macosX86), ("windows-x86_64", .windowsX86),
   ("linux-riscv64", .linuxRV)]

def main : IO Unit := do
  for (name, profile) in profiles do
    let site := linkedSite profile
    let words := [site.entry.toNat, site.call.toNat, site.callBytes.length] ++
      (callerBytes profile).map UInt8.toNat
    IO.println (String.intercalate " " (name :: words.map toString))
