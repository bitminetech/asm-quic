import Expected.QuicShellSockaddrARM64
import Expected.QuicShellSockaddrX86_64
import Expected.QuicShellSockaddrRISCV64

open Quic.ShellSockaddr

def writeImage (path : System.FilePath) (bytes : List UInt8) : IO Unit :=
  IO.FS.writeBinFile path ⟨bytes.toArray⟩

def main (args : List String) : IO UInt32 := do
  let [out] := args | throw (IO.userError "usage: lean --run QuicShellSockaddrImages.lean OUTPUT_DIR")
  let directory := System.FilePath.mk out
  IO.FS.createDirAll directory
  for (name, os) in [("linux", OS.linux), ("macos", .macos), ("windows", .windows)] do
    writeImage (directory / (name ++ "-x86_64.bin")) (X86_64.bytes os)
    let bytes := (ARM64.words os).flatMap Arm64.Program.wordToBytesLE
    writeImage (directory / (name ++ "-arm64.bin")) (bytes.map (fun b => UInt8.ofNat b.toNat))
  writeImage (directory / "linux-riscv64.bin") RISCV64.bytes
  pure 0
