import Expected.QuicActionARM64
import Expected.QuicZeroARM64
import Expected.QuicHkdfExtractARM64Program
import Expected.QuicHkdfExtractARM64Trace
import Expected.QuicHkdfExtractMemory

namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Crypto.HMACSHA256.ARM64 (programAt routineAddress shaAddress localBodies)

abbrev OS := Quic.Action.ARM64.OS
def win : OS → Bool | .windows => true | _ => false
def pointers (s : State) : Inputs := ⟨reg s 0,reg s 1,reg s 2⟩
def bottom (s : State) := s.sp - 1200
def stack (s : State) := s.sp - 112
def work (s : State) := s.sp - 384
def slotAddr (a : Address) (i : Nat) := offset a (8 * i)
def stackFree (s : State) (p : Address) := p.toNat < s.sp.toNat - 1200 ∨ s.sp.toNat ≤ p.toNat
def free (s : State) (p : Address) := stackFree s p ∧ ¬ within (reg s 2) 32 p
def Readable (m : Memory) (a : Address) (n : Nat) :=
  ∀ i k, i+k ≤ n → m.canRead (offset a i) k = true

structure Entry (os : OS) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1200 ≤ s.sp.toNat
  buffers : Buffers (bottom s) 1200 (pointers s)
  sourceRead : ∀ a, (a = reg s 0 ∨ a = reg s 1) → a ≠ 0 → Readable s.mem a 32
  outputWrite : ∀ a, within (reg s 2) 32 a → s.mem.canWrite a 1 = true
  codeEnd : base.toNat + 420 ≤ 2^64
  code : HasImage (win os) base s.mem
  codeFree : ∀ i < 420, free s (offset base i)
  copyExtent : (copyPC base).toNat + 56 ≤ 2^64
  copyLoaded : Quic.Copy.ARM64.HasImage (copyPC base) s.mem
  copyFree : ∀ i < 56, free s (offset (copyPC base) i)
  zeroExtent : (zeroPC base).toNat + 48 ≤ 2^64
  zeroLoaded : Quic.Zero.ARM64.HasImage (zeroPC base) s.mem
  zeroFree : ∀ i < 48, free s (offset (zeroPC base) i)
  stackRead : Readable s.mem (s.sp-1200) 1200
  stackWrite : ∀ i k, i+k ≤ 1200 → s.mem.canWrite (offset (s.sp-1200) i) k = true
  shaExtent : (shaAddress (hmacPC (win os) base)).toNat + 896 ≤ 2^64
  shaLoaded : (Crypto.ARM64.Imported.program (shaAddress (hmacPC (win os) base))).CodeLoaded s.mem
  shaFree : ∀ p, within (shaAddress (hmacPC (win os) base)) 896 p → free s p
  crypto : ∀ r ∈ localBodies, let pc := routineAddress (hmacPC (win os) base) r
    pc.toNat + r.image.size ≤ 2^64 ∧ (programAt r pc).CodeLoaded s.mem ∧
      ∀ i < r.image.size, free s (offset pc i)

def Public (s t : State) :=
  s.sp = t.sp ∧ pointers s = pointers t ∧ reg s 30 = reg t 30

end Quic.HkdfExtract.ARM64
