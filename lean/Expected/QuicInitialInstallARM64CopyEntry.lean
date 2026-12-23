import Expected.QuicCopyARM64
import Expected.QuicInitialInstallARM64Entry
import Expected.QuicInitialKeysARM64Child
import Expected.QuicInitialInstallMemory
namespace Quic.InitialInstall.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

open Quic.HeapFree.Registered (Event)

open Quic.InstallKeys (Direction)

structure CopyCode (base : Address) (s : State) : Prop where
  loaded : Quic.Copy.ARM64.HasImage (copyPC base) s.mem
  separate : ∀ i < 56, free s (offset (copyPC base) i)

end Quic.InitialInstall.ARM64
