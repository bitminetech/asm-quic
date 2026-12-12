import Expected.QuicIdleResetLinked

open Quic.IdleReset.Linked
open Quic.PTOPeriodUncapped.Linked (Profile)

def registrations : List (String × Profile) :=
  [("linux-x86_64", .linuxX86), ("macos-x86_64", .macosX86), ("windows-x86_64", .windowsX86),
   ("linux-arm64", .linuxArm), ("macos-arm64", .macosArm), ("windows-arm64", .windowsArm),
   ("linux-riscv64", .linuxRV)]

def main : IO Unit := do
  for (name, profile) in registrations do
    let base := entry profile
    let sites := (incoming profile).map fun s =>
      (s.offset, s.callBytes.map UInt8.toNat, s.continuationBytes.map UInt8.toNat)
    let registration := (base.toNat, (base-ptoDistance profile).toNat,
      (base+ptoContinuationOffset profile).toNat, sites, (byteImage profile).map UInt8.toNat)
    IO.FS.writeFile (name ++ ".txt") (reprStr registration)
