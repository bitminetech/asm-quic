import Expected.QuicUnprotectARM64Program
import Expected.QuicInitialDeriveARM64Outcome
import Expected.QuicUnprotectMemory
import Expected.QuicExpandLabelARM64Outcome
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.Unprotect.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

abbrev OS := Quic.Action.ARM64.OS
abbrev win := Quic.ExpandLabel.ARM64.win

def copyPC (base : Address) := base-5072
def childPC (base : Address) := base-1184
def maskPC (base : Address) := base-848
def bottom (s : State) := s.sp - 1728
def pointers (s : State) : Args := ⟨reg s 0,reg s 1,reg s 2,reg s 3,reg s 4⟩
def stack (s : State) := s.sp - 112
def slotAddr (a : Address) (i : Nat) := offset a (8 * i)
def stackFree (s : State) (p : Address) := p.toNat < s.sp.toNat - 1728 ∨ s.sp.toNat ≤ p.toNat
def free (s : State) (p : Address) := stackFree s p ∧ ¬writable (pointers s) p
def Readable (m : Memory) (a : Address) (n : Nat) :=
  ∀ i k, i+k ≤ n → m.canRead (offset a i) k = true

structure Entry (os : OS) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1728 ≤ s.sp.toNat
  buffers : Buffers (bottom s) 1728 (pointers s)
  codeEnd : base.toNat + 356 ≤ 2^64
  code : HasImage (win os) base s.mem
  codeFree : ∀ i < 356, free s (offset base i)
  stackRead : Readable s.mem (s.sp-1728) 1728
  stackWrite : ∀ i k, i+k ≤ 1728 → s.mem.canWrite (offset (s.sp-1728) i) k = true
  keyRead : Readable s.mem (reg s 0) 48
  packetRead : Readable s.mem (reg s 1) (reg s 3).toNat
  workRead : Readable s.mem (reg s 4) 3400
  packetWrite : ∀ i k, i+k ≤ (reg s 3).toNat → s.mem.canWrite (offset (reg s 1) i) k = true
  workWrite : ∀ i k, i+k ≤ 3400 → s.mem.canWrite (offset (reg s 4) i) k = true

def Public (s t : State) :=
  s.sp = t.sp ∧ pointers s = pointers t ∧ reg s 30 = reg t 30

end Quic.Unprotect.ARM64
