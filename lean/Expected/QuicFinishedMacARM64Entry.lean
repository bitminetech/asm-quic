import Expected.QuicFinishedMacARM64Path
import Expected.QuicFinishedMacMemory
import Expected.QuicExpandLabelARM64Outcome
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.FinishedMac.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

abbrev OS := Quic.Action.ARM64.OS
abbrev win := Quic.ExpandLabel.ARM64.win

def expandPC (base : Address) := base - 17760
def hashPC (base : Address) := base - 624
def copyPC (base : Address) := base - 20288
def hmacPC (w : Bool) (base : Address) := Quic.ExpandLabel.ARM64.hmacPC w (expandPC base)
def tls (s : State) := reg s 20
def count (s : State) := (s.mem.read64 (tls s+704+16)).toNat
def bottom (s : State) := s.sp - 1792
def pointers (base : Address) (s : State) : Args :=
  ⟨tls s,reg s 0,base+18087,reg s 1,atByte (bottom s) 1432,atByte (bottom s) 1488⟩
def stack (s : State) := s.sp - 112
def work (s : State) := s.sp - 384
def slotAddr (a : Address) (i : Nat) := offset a (8 * i)
def stackFree (s : State) (p : Address) := p.toNat < s.sp.toNat - 1792 ∨ s.sp.toNat ≤ p.toNat
def free (s : State) (p : Address) := stackFree s p ∧ ¬within (tls s+616) 32 p ∧ ¬within (reg s 1) 32 p
def Readable (m : Memory) (a : Address) (n : Nat) :=
  ∀ i k, i+k ≤ n → m.canRead (offset a i) k = true

structure Entry (os : OS) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1792 ≤ s.sp.toNat
  buffers : Buffers (bottom s) 1792 (pointers base s)
  codeEnd : base.toNat + 308 ≤ 2^64
  code : HasImage (win os) base s.mem
  codeFree : ∀ i < 308, free s (offset base i)
  copyExtent : (copyPC base).toNat + 56 ≤ 2^64
  copyLoaded : Quic.Copy.ARM64.HasImage (copyPC base) s.mem
  copyFree : ∀ i < 56, free s (offset (copyPC base) i)
  stackRead : Readable s.mem (s.sp-1792) 1792
  stackWrite : ∀ i k, i+k ≤ 1792 → s.mem.canWrite (offset (s.sp-1792) i) k = true
  literal : Quic.ExpandLabel.collect s.mem.read8 (base+18087) 8 = label
  alignedTLS : (tls s).toNat % 8 = 0
  length : count s ≤ 7440

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 0 = reg t 0 ∧ reg s 1 = reg t 1 ∧ tls s = tls t ∧
  count s = count t ∧ reg s 30 = reg t 30

end Quic.FinishedMac.ARM64
