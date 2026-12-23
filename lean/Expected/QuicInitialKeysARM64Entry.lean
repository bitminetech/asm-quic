import Expected.QuicInitialKeysARM64Program
import Expected.QuicInitialDeriveARM64Outcome
import Expected.QuicInitialDeriveMemory
import Expected.QuicExpandLabelARM64Outcome
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.InitialKeys.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

abbrev OS := Quic.Action.ARM64.OS
abbrev win := Quic.ExpandLabel.ARM64.win

open Quic.InitialDerive (Args Buffers literals)

def childPC (base : Address) := base+96
def count (s : State) := (s.mem.read64 (reg s 0)).toNat
def bottom (s : State) := s.sp - 2000
def pointers (base : Address) (s : State) : Args :=
  ⟨reg s 1,reg s 0,childPC base+4472⟩
def stack (s : State) := s.sp - 96
def slotAddr (a : Address) (i : Nat) := offset a (8 * i)
def stackFree (s : State) (p : Address) := p.toNat < s.sp.toNat - 2000 ∨ s.sp.toNat ≤ p.toNat
def free (s : State) (p : Address) := stackFree s p ∧ ¬within (reg s 1) 96 p
def Readable (m : Memory) (a : Address) (n : Nat) :=
  ∀ i k, i+k ≤ n → m.canRead (offset a i) k = true

structure Entry (os : OS) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 2000 ≤ s.sp.toNat
  buffers : Buffers (bottom s) 2000 (pointers base s)
  codeEnd : base.toNat + 96 ≤ 2^64
  code : HasImage (win os) base s.mem
  codeFree : ∀ i < 96, free s (offset base i)
  stackRead : Readable s.mem (s.sp-2000) 2000
  stackWrite : ∀ i k, i+k ≤ 2000 → s.mem.canWrite (offset (s.sp-2000) i) k = true
  literal : Quic.ExpandLabel.collect s.mem.read8 (childPC base+4472) 60 = literals
  poolAligned : (childPC base+4472).toNat % 8 = 0
  cidAligned : (reg s 0).toNat % 8 = 0
  dstAligned : (reg s 1).toNat % 8 = 0
  cidRead : Readable s.mem (reg s 0) 32
  poolRead : Readable s.mem (childPC base+4472) 60
  dstWrite : ∀ i k, i+k ≤ 96 → s.mem.canWrite (offset (reg s 1) i) k = true

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 1 = reg t 1 ∧ reg s 0 = reg t 0 ∧
  count s = count t ∧ reg s 30 = reg t 30

end Quic.InitialKeys.ARM64
