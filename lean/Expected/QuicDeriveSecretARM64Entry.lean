import Expected.QuicDeriveSecretMemory
import Expected.QuicExpandLabelARM64Outcome
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered
import Expected.QuicDeriveSecretARM64Program
namespace Quic.DeriveSecret.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


def hashPC (base : Address) := base+48+(-560)
def tls (s : State) := reg s 20
def expandPC (base : Address) := base+80+(-17728)
def bottom (s : State) := s.sp - 1504
def pointers (s : State) : Args := ⟨tls s,reg s 0,reg s 1,reg s 2,reg s 3⟩
def count (s : State) := (s.mem.read64 (tls s + 704 + 16)).toNat
def stack (s : State) := s.sp - 96
def free (s : State) (p : Address) := p.toNat < s.sp.toNat - 1504 ∨ s.sp.toNat ≤ p.toNat
def other (s : State) (p : Address) := p.toNat < (tls s).toNat ∨ (tls s).toNat+8168 ≤ p.toNat

/-- Register values at the nested call, viewed in the original memory.
The actual saved frame is constructed by the fetched prefix. -/
def seed (base : Address) (s : State) : State :=
  {s with sp := stack s, pc := hashPC base,
          regs := ((((((s.regs.write 29 (stack s)).write 21 (reg s 0)).write 22 (reg s 1)).write 23
            (reg s 2)).write 24 (reg s 3)).write 0 (tls s)).write 30 (base+52)}

structure Entry (base delta : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1504 ≤ s.sp.toNat
  separate : s.sp.toNat ≤ (tls s).toNat ∨ (tls s).toNat+8168 ≤ s.sp.toNat-1504
  codeEnd : base.toNat+112 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 112, free s (offset base i) ∧ other s (offset base i)
  readStack : ∀ i < 12, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 12, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  inputs : Buffers (bottom s) 1504 (pointers s)
  outFree : ∀ i < 112, ¬Quic.HkdfExtract.within (reg s 3) 32 (offset base i)
  hash : Native.Entry (hashPC base) delta (seed base s)
  hashFree : ∀ i < 68, free s (offset (hashPC base) i)
  shaFree : ∀ i < 896, free s (offset (Native.target (hashPC base) delta) i)

def Public (s t : State) :=
  s.sp = t.sp ∧ tls s = tls t ∧ reg s 30 = reg t 30 ∧ count s = count t ∧ pointers s = pointers t

inductive Path (base : Address) : State → List Event → State → Prop
  | done (s) : Path base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 28) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (rest : Path base ((program base).evalInst i s) tail t) :
      Path base s (observe base k s :: tail) t

end Quic.DeriveSecret.ARM64
