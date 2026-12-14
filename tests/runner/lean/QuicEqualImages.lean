import Lean
import Expected.QuicEqualARM64Baseline
import Expected.QuicEqualX86_64Baseline
import Expected.QuicEqualRISCV64Baseline

open Lean Quic.Equal.Registered Quic.Put24.Contract

private def profiles : List (String × Profile × List UInt8) :=
  let arm := (Quic.Equal.ARM64.registered .linux).image
  let x86 := (Quic.Equal.X86_64.registered .linux).image
  let rv := Quic.Equal.RISCV64.imageBytes.map UInt8.ofBitVec
  [("linux-arm64", .linuxArm, arm), ("windows-arm64", .windowsArm, arm), ("macos-arm64", .macosArm, arm),
   ("linux-x86_64", .linuxX86, x86), ("windows-x86_64", .windowsX86, x86), ("macos-x86_64", .macosX86, x86),
   ("linux-riscv64", .linuxRV, rv)]

private def certificate (name : String) (profile : Profile) (image : List UInt8) : Json :=
  Json.mkObj [("name", toJson name), ("entry", toJson (linkedEntry profile).toNat),
    ("sites", toJson (sites profile).toArray), ("image", toJson (image.map UInt8.toNat)),
    ("tails", toJson ((tailIncoming profile).map fun site => Json.mkObj
      [("caller", toJson (match site.caller with | .cidIs => "quic_cid_is" | .bytesIs => "quic_bytes_is")),
       ("offset", toJson site.offset), ("call", toJson (site.jump.map UInt8.toNat))])),
    ("calls", toJson ((incoming profile).map fun site => Json.mkObj
      [("caller", toJson (match site.caller with
          | .onFin => "quic_on_fin" | .onRetry => "quic_on_retry" | .packetIn => "quic_packet_in")),
       ("offset", toJson site.offset), ("call", toJson (site.call.map UInt8.toNat)),
       ("first", toJson (site.first.map UInt8.toNat)), ("second", toJson (site.second.map UInt8.toNat))]))]

def main : IO Unit :=
  IO.println (toJson (profiles.map fun (name, profile, image) => certificate name profile image)).compress
