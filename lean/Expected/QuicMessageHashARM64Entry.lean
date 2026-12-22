import Expected.QuicMessageHashMemory
import Expected.QuicTlsHashARM64Registered
import Expected.QuicMessageHashARM64Program
namespace Quic.MessageHash.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


def hashPC (base : Address) := base+32+(-9280)
def tls (s : State) := reg s 20
def count (s : State) := (s.mem.read64 (tls s + 704 + 16)).toNat
def stack (s : State) := s.sp - 112
def free (s : State) (p : Address) := p.toNat < s.sp.toNat - 624 ∨ s.sp.toNat ≤ p.toNat
def other (s : State) (p : Address) := p.toNat < (tls s).toNat ∨ (tls s).toNat+8168 ≤ p.toNat

/-- Register values at the nested call, viewed in the original memory.
The actual saved frame is constructed by the fetched prefix. -/
def seed (base : Address) (s : State) : State :=
  {s with sp := stack s, pc := hashPC base,
          regs := ((s.regs.write 29 (stack s)).write 0 (tls s)).write 30 (base+36)}

structure Entry (base delta : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 624 ≤ s.sp.toNat
  separate : s.sp.toNat ≤ (tls s).toNat ∨ (tls s).toNat+8168 ≤ s.sp.toNat-624
  codeEnd : base.toNat+200 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 200, free s (offset base i) ∧ other s (offset base i)
  readStack : ∀ i < 14, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 14, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  readSource : ∀ i < 4, s.mem.canRead (offset (tls s) (616+8*i)) 8 = true
  writeTarget : ∀ i < 4, s.mem.canWrite (offset (tls s) (732+8*i)) 8 = true
  writeHeader : ∀ i < 4, s.mem.canWrite (offset (tls s) (728+i)) 1 = true
  writeLength : s.mem.canWrite (tls s+720) 8 = true
  hash : Native.Entry (hashPC base) delta (seed base s)
  hashFree : ∀ i < 68, free s (offset (hashPC base) i)
  shaFree : ∀ i < 896, free s (offset (Native.target (hashPC base) delta) i)

def Public (s t : State) :=
  s.sp = t.sp ∧ tls s = tls t ∧ reg s 30 = reg t 30 ∧ count s = count t

inductive Path (base : Address) : State → List Event → State → Prop
  | done (s) : Path base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 50) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (rest : Path base ((program base).evalInst i s) tail t) :
      Path base s (observe base k s :: tail) t

end Quic.MessageHash.ARM64
