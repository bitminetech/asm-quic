import Expected.QuicHpCoreARM64Outcome
import Expected.QuicUnprotectARM64Entry
namespace Quic.Unprotect.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

open Crypto.Baseline (BorrowScope)

def Available (s t : State) :=
  t.sp = stack s ∧ Quic.HpCore.ARM64.pointers t = (pointers s).hp ∧
  (∀ a, free s a → t.mem.cells a = s.mem.cells a) ∧
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  (∀ a n, s.mem.canRead a n = true → t.mem.canRead a n = true)

structure Grants (os : OS) (base : Address) (s : State) (scope : BorrowScope) : Prop where
  childEnd : (childPC base).toNat + 156 ≤ 2^64
  childCode : Quic.HpCore.ARM64.HasImage (win os) (childPC base) s.mem
  childFree : ∀ i < 156, free s (offset (childPC base) i)
  resources : ∀ t, Available s t → Quic.HpCore.ARM64.Grants os (childPC base) t scope

end Quic.Unprotect.ARM64
