import Expected.QuicFinMessageARM64Path
import Expected.QuicFinMessageMemory
import Expected.QuicFinishedMacARM64Outcome
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.FinMessage.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

abbrev OS := Quic.Action.ARM64.OS
abbrev win := Quic.ExpandLabel.ARM64.win

def macPC (base : Address) := base - 3040
def tls (s : State) := reg s 20
def count (s : State) := (s.mem.read64 (tls s+704+16)).toNat
def bottom (s : State) := s.sp - 1888
def pointers (base : Address) (s : State) : Args :=
  ⟨tls s,reg s 1,macPC base+18087,reg s 0⟩
def stack (s : State) := s.sp - 96
def slotAddr (a : Address) (i : Nat) := offset a (8 * i)
def stackFree (s : State) (p : Address) := p.toNat < s.sp.toNat - 1888 ∨ s.sp.toNat ≤ p.toNat
def free (s : State) (p : Address) := stackFree s p ∧ ¬within (tls s+616) 32 p ∧ ¬within (reg s 0) 36 p
def Readable (m : Memory) (a : Address) (n : Nat) :=
  ∀ i k, i+k ≤ n → m.canRead (offset a i) k = true

structure Entry (os : OS) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1888 ≤ s.sp.toNat
  buffers : Buffers (bottom s) 1888 (pointers base s)
  codeEnd : base.toNat + 100 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 100, free s (offset base i)
  headerWrite : ∀ i < 4, s.mem.canWrite (offset (reg s 0) i) 1 = true
  stackRead : Readable s.mem (s.sp-1888) 1888
  stackWrite : ∀ i k, i+k ≤ 1888 → s.mem.canWrite (offset (s.sp-1888) i) k = true
  literal : Quic.ExpandLabel.collect s.mem.read8 (macPC base+18087) 8 = Quic.FinishedMac.label
  alignedTLS : (tls s).toNat % 8 = 0
  length : count s ≤ 7440

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 0 = reg t 0 ∧ reg s 1 = reg t 1 ∧ tls s = tls t ∧
  count s = count t ∧ reg s 30 = reg t 30

end Quic.FinMessage.ARM64
