import Expected.QuicHpCoreARM64Program
import Expected.QuicInitialDeriveARM64Outcome
import Expected.QuicHpCoreMemory
import Expected.QuicExpandLabelARM64Outcome
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.HpCore.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

abbrev OS := Quic.Action.ARM64.OS
abbrev win := Quic.ExpandLabel.ARM64.win

def childPC (os : OS) (base : Address) := if win os then base-34224 else base+74128
def bottom (s : State) := s.sp - 1616
def pointers (s : State) : Args := ⟨reg s 0, reg s 1, reg s 2⟩
def stack (s : State) := s.sp - 96
def slotAddr (a : Address) (i : Nat) := offset a (8 * i)
def stackFree (s : State) (p : Address) := p.toNat < s.sp.toNat - 1616 ∨ s.sp.toNat ≤ p.toNat
def free (s : State) (p : Address) := stackFree s p ∧ ¬within (reg s 2) 16 p
def Readable (m : Memory) (a : Address) (n : Nat) :=
  ∀ i k, i+k ≤ n → m.canRead (offset a i) k = true

structure Entry (os : OS) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1616 ≤ s.sp.toNat
  buffers : Buffers (bottom s) 1616 (pointers s)
  codeEnd : base.toNat + 156 ≤ 2^64
  code : HasImage (win os) base s.mem
  codeFree : ∀ i < 156, free s (offset base i)
  stackRead : Readable s.mem (s.sp-1616) 1616
  stackWrite : ∀ i k, i+k ≤ 1616 → s.mem.canWrite (offset (s.sp-1616) i) k = true
  keyRead : Readable s.mem (reg s 0) 16
  sampleRead : Readable s.mem (reg s 1) 16
  maskWrite : ∀ i k, i+k ≤ 16 → s.mem.canWrite (offset (reg s 2) i) k = true

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 0 = reg t 0 ∧ reg s 1 = reg t 1 ∧ reg s 2 = reg t 2 ∧ reg s 30 = reg t 30

end Quic.HpCore.ARM64
