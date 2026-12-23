import Expected.QuicInitialInstallX86Entry
import Expected.QuicInitialKeysX86Child
import Expected.QuicInitialInstallMemory
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)


def Available (s t : Cpu) :=
  t.regs.rsp = atByte (bottom s) 1928 ∧ t.regs.rdi = atByte (bottom s) 1968 ∧ t.regs.rsi = s.regs.rdi ∧
  ∀ a, ¬within (bottom s) 2144 a → t.mem.read a = s.mem.read a

structure Grants (os : OS) (base : Val) (s : Cpu) : Prop where
  childEnd : (childPC base).toNat + 429 ≤ 2^64
  childCode : readsImage s.mem.read (childPC base) (Quic.InitialDerive.Registered.x86Image (win os))
  childFree : ∀ i < 429, free s (atByte (childPC base) i)
  childValid : ∀ i < 429, canonical (atByte (childPC base) i) = true
  resources : ∀ t, Available s t → Quic.InitialDerive.X86_64.Grants os (childPC base) t

end Quic.InitialInstall.X86_64
