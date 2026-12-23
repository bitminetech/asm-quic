import Proofs.QuicInitialInstallX86Jump
import Proofs.QuicHkdfExtractDelta

namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


theorem Entry.low (e : Entry os base s) : (bottom s).toNat = s.regs.rsp.toNat - 2136 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le (show (2136 : Val).toNat ≤ s.regs.rsp.toNat from e.stackLower)]
  rfl

theorem Entry.off (e : Entry os base s) : stackFree s a ↔ ¬ within (bottom s) 2144 a := by
  rw [stackFree,outside,within,e.low]
  omega

def Fixed (s : Cpu) (m : Mem) := Delta (bottom s) 0 2088 (spills s 6).read m.read

theorem Fixed.same (f : Fixed s m) (e : Entry os base s) (sep : ¬ within (bottom s) 2144 a) :
    m.read a = s.mem.read a := by
  have ha := e.off.mpr sep
  refine (Delta.outside f e.stack (by decide) (by decide) sep).trans
    (prologueAway e 6 (by decide) ?_)
  unfold stackFree outside at ha
  unfold outside
  omega

theorem Fixed.code (f : Fixed s m) (e : Entry os base s) :
    readsImage m.read base (x86Image (win os)) := by
  intro i hi
  have w := e.codeSeparate i (by rwa [imageLength] at hi)
  exact (f.same e (e.off.mp w.1)).trans (e.code _ hi)

theorem Fixed.next (f : Fixed s m) (e : Entry os base s)
    (d : Delta (bottom s) i n m.read l.read) (bound : i+n ≤ 2088) : Fixed s l :=
  Delta.trans f (d.widen e.stack (by omega) bound (by omega))

theorem stored (m : Mem) (s : Cpu) (e : Entry os base s) (v : Val) (fit : i+8 ≤ 2144) :
    Delta (bottom s) i 8 m.read (m.writeSize .q (spot s i) v).read := by
  intro p off
  apply writeN_outside
  intro q hq eq
  change q < 8 at hq
  exact off (eq.symm ▸ inside (e.stack.segment (i:=i) (by omega) fit) hq)

theorem Fixed.write (f : Fixed s m) (e : Entry os base s) (v : Val) (fit : i+8 ≤ 2088) :
    Fixed s (m.writeSize .q (spot s i) v) :=
  f.next e (stored m s e v (by omega)) fit

end Quic.InitialInstall.X86_64
