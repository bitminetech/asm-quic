import Expected.QuicHpCoreX86Outcome
import Expected.QuicUnprotectX86Entry
namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)

open Crypto.Baseline (Authority)

def Available (s t : Cpu) :=
  t.regs.rsp = atByte (bottom s) 1616 ∧ Quic.HpCore.X86_64.pointers t = (pointers s).hp ∧
  ∀ a, free s a → t.mem.read a = s.mem.read a

structure Grants (os : OS) (base : Val) (s : Cpu) (auth : Authority) : Prop where
  childEnd : (childPC base).toNat + 153 ≤ 2^64
  childCode : readsImage s.mem.read (childPC base) (Quic.HpCore.Registered.x86Image (win os))
  childFree : ∀ i < 153, free s (atByte (childPC base) i)
  childValid : ∀ i < 153, canonical (atByte (childPC base) i) = true
  resources : ∀ t, Available s t → Quic.HpCore.X86_64.Grants os (childPC base) t auth

end Quic.Unprotect.X86_64
