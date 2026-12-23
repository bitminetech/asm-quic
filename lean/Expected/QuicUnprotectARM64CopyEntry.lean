import Expected.QuicCopyARM64
import Expected.QuicUnprotectARM64Entry
namespace Quic.Unprotect.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

open Quic.HeapFree.Registered (Event)



structure CopyCode (base : Address) (s : State) : Prop where
  loaded : Quic.Copy.ARM64.HasImage (copyPC base) s.mem
  separate : ∀ i < 56, free s (offset (copyPC base) i)

end Quic.Unprotect.ARM64
