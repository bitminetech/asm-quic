import Expected.QuicInitialInstallARM64Entry
import Expected.QuicInitialKeysARM64Child
import Expected.QuicInitialInstallMemory
namespace Quic.InitialInstall.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

open Quic.HeapFree.Registered (Event)

def Available (s t : State) :=
  t.sp = atByte (bottom s) 1904 ∧ reg t 0 = atByte (bottom s) 1904 ∧ reg t 1 = reg s 0 ∧
  Quic.StreamAdvance.ARM64.MemoryFrame (fun _ => True) s.mem t.mem ∧
  ∀ a, stackFree s a → t.mem.cells a = s.mem.cells a

structure Grants (os : OS) (base : Address) (s : State) : Prop where
  childEnd : (childPC base).toNat + 460 ≤ 2^64
  childFree : ∀ i < 460, free s (offset (childPC base) i)
  copyExtent : (Quic.InitialDerive.ARM64.copyPC (childPC base)).toNat + 56 ≤ 2^64
  copyFree : ∀ i < 56, free s (offset (Quic.InitialDerive.ARM64.copyPC (childPC base)) i)
  resources : ∀ t, Available s t →
    Quic.InitialDerive.ARM64.HasImage (win os) (childPC base) t.mem ∧
    Quic.Copy.ARM64.HasImage (Quic.InitialDerive.ARM64.copyPC (childPC base)) t.mem ∧
    Quic.InitialDerive.ARM64.Grants os (childPC base) t

end Quic.InitialInstall.ARM64
