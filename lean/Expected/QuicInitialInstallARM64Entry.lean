import Expected.QuicInitialInstallARM64Program
import Expected.QuicInitialDeriveARM64Outcome
import Expected.QuicInitialInstallMemory
import Expected.QuicExpandLabelARM64Outcome
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.InitialInstall.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

abbrev OS := Quic.Action.ARM64.OS
abbrev win := Quic.ExpandLabel.ARM64.win

open Quic.InitialDerive (literals)

def copyPC (base : Address) := base-52208
def childPC (base : Address) := base-48832
def count (s : State) := (s.mem.read64 (reg s 0)).toNat
def roleWord (s : State) := s.mem.read64 (reg s 19+16)
def bottom (s : State) := s.sp - 2112
def pointers (base : Address) (s : State) : Args :=
  ⟨reg s 19,reg s 0,childPC base+4472⟩
def stack (s : State) := s.sp - 112
def slotAddr (a : Address) (i : Nat) := offset a (8 * i)
def stackFree (s : State) (p : Address) := p.toNat < s.sp.toNat - 2112 ∨ s.sp.toNat ≤ p.toNat
def free (s : State) (p : Address) := stackFree s p ∧ ¬within (reg s 19+344) 8 p ∧ ¬within (reg s 19+616) 96 p
def Readable (m : Memory) (a : Address) (n : Nat) :=
  ∀ i k, i+k ≤ n → m.canRead (offset a i) k = true

structure Entry (os : OS) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 2112 ≤ s.sp.toNat
  length : count s ≤ 20
  roleOK : roleWord s = 0 ∨ roleWord s = 1
  buffers : Buffers (bottom s) 2112 (pointers base s)
  codeEnd : base.toNat + 316 ≤ 2^64
  code : HasImage (win os) base s.mem
  codeFree : ∀ i < 316, free s (offset base i)
  stackRead : Readable s.mem (s.sp-2112) 2112
  stackWrite : ∀ i k, i+k ≤ 2112 → s.mem.canWrite (offset (s.sp-2112) i) k = true
  literal : Quic.ExpandLabel.collect s.mem.read8 (childPC base+4472) 60 = literals
  poolAligned : (childPC base+4472).toNat % 8 = 0
  cidAligned : (reg s 0).toNat % 8 = 0
  connAligned : (reg s 19).toNat % 8 = 0
  cidRead : Readable s.mem (reg s 0) 32
  poolRead : Readable s.mem (childPC base+4472) 60
  roleRead : s.mem.canRead (reg s 19+16) 8 = true
  flagsRead : s.mem.canRead (reg s 19+344) 8 = true
  flagsWrite : s.mem.canWrite (reg s 19+344) 8 = true
  dstWrite : ∀ i k, i+k ≤ 96 → s.mem.canWrite (offset (reg s 19+616) i) k = true

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 19 = reg t 19 ∧ reg s 0 = reg t 0 ∧
  roleWord s = roleWord t ∧ count s = count t ∧ reg s 30 = reg t 30

end Quic.InitialInstall.ARM64
