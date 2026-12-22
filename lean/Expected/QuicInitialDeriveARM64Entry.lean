import Expected.QuicInitialDeriveARM64Program
import Expected.QuicHkdfExtractARM64Trace
import Expected.QuicInitialDeriveMemory
import Expected.QuicExpandLabelARM64Outcome
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.InitialDerive.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

abbrev OS := Quic.Action.ARM64.OS
abbrev win := Quic.ExpandLabel.ARM64.win

def expandPC (base : Address) := base - 848
def derivePC (base : Address) := base - 272
def count (s : State) := (s.mem.read64 (reg s 1)).toNat
def bottom (s : State) := s.sp - 1904
def pointers (base : Address) (s : State) : Args :=
  ⟨reg s 0,reg s 1,base+4472⟩
def stack (s : State) := s.sp - 112
def work (s : State) := s.sp - 400
def slotAddr (a : Address) (i : Nat) := offset a (8 * i)
def stackFree (s : State) (p : Address) := p.toNat < s.sp.toNat - 1904 ∨ s.sp.toNat ≤ p.toNat
def free (s : State) (p : Address) := stackFree s p ∧ ¬within (reg s 0) 96 p
def Readable (m : Memory) (a : Address) (n : Nat) :=
  ∀ i k, i+k ≤ n → m.canRead (offset a i) k = true

structure Entry (os : OS) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1904 ≤ s.sp.toNat
  buffers : Buffers (bottom s) 1904 (pointers base s)
  codeEnd : base.toNat + 460 ≤ 2^64
  code : HasImage (win os) base s.mem
  codeFree : ∀ i < 460, free s (offset base i)
  copyExtent : (copyPC base).toNat + 56 ≤ 2^64
  copyLoaded : Quic.Copy.ARM64.HasImage (copyPC base) s.mem
  copyFree : ∀ i < 56, free s (offset (copyPC base) i)
  stackRead : Readable s.mem (s.sp-1904) 1904
  stackWrite : ∀ i k, i+k ≤ 1904 → s.mem.canWrite (offset (s.sp-1904) i) k = true
  literal : Quic.ExpandLabel.collect s.mem.read8 (base+4472) 60 = literals
  poolAligned : (base+4472).toNat % 8 = 0
  cidAligned : (reg s 1).toNat % 8 = 0
  dstAligned : (reg s 0).toNat % 8 = 0
  length : count s ≤ 20
  cidRead : Readable s.mem (reg s 1) 32
  poolRead : Readable s.mem (base+4472) 60
  dstWrite : ∀ i k, i+k ≤ 96 → s.mem.canWrite (offset (reg s 0) i) k = true

open Crypto.HMACSHA256.ARM64 (programAt routineAddress shaAddress localBodies)

structure ExtractCode (os : OS) (base : Address) (s : State) : Prop where
  shaExtent : (shaAddress (hmacPC (win os) base)).toNat + 896 ≤ 2^64
  shaLoaded : (Crypto.ARM64.Imported.program (shaAddress (hmacPC (win os) base))).CodeLoaded s.mem
  shaFree : ∀ p, within (shaAddress (hmacPC (win os) base)) 896 p → free s p
  crypto : ∀ r ∈ localBodies, let pc := routineAddress (hmacPC (win os) base) r
    pc.toNat + r.image.size ≤ 2^64 ∧ (programAt r pc).CodeLoaded s.mem ∧
      ∀ i < r.image.size, free s (offset pc i)

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 0 = reg t 0 ∧ reg s 1 = reg t 1 ∧
  count s = count t ∧ reg s 30 = reg t 30

end Quic.InitialDerive.ARM64
