import Proofs.QuicUnprotectX86Jump
import Proofs.QuicHkdfExtractDelta
import Proofs.QuicUnprotectLayout

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


theorem Entry.low (e : Entry os base s) : (bottom s).toNat = s.regs.rsp.toNat - 1728 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le (show (1728 : Val).toNat ≤ s.regs.rsp.toNat from e.stackLower)]
  rfl

theorem Entry.off (e : Entry os base s) : stackFree s a ↔ ¬ within (bottom s) 1736 a := by
  rw [stackFree,outside,within,e.low]
  omega

theorem Entry.bound (e : Entry os base s) : (bottom s).toNat + 1736 ≤ 2^64 := by
  rw [e.low]
  have := e.stackLower
  have := e.stackUpper
  omega

theorem Entry.absolute (e : Entry os base s) (hi : i < 1736) :
    within (bottom s) 1736 (atByte (bottom s) i) := inside e.bound hi

theorem Entry.slot (e : Entry os base s) (hi : i < 1736) :
    (spot s i).toNat = s.regs.rsp.toNat - 1728 + i := by
  rw [spot,index e.bound hi,e.low]

def Fixed (s : Cpu) (m : Mem) := Delta (bottom s) 0 1680 (spills s 6).read m.read

theorem Fixed.same (f : Fixed s m) (e : Entry os base s) (sep : ¬ within (bottom s) 1736 a) :
    m.read a = s.mem.read a := by
  have ha := e.off.mpr sep
  refine (f a (by rw [show atByte (bottom s) 0 = bottom s from BitVec.add_zero _];unfold within at *;omega)).trans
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
    (d : Delta (bottom s) i n m.read l.read) (bound : i+n ≤ 1680) : Fixed s l := by
  apply Delta.trans f
  intro a off
  apply d
  rw [within,index e.bound (show i < 1736 by omega)]
  rw [within,show atByte (bottom s) 0 = bottom s from BitVec.add_zero _] at off
  omega

theorem stored (m : Mem) (s : Cpu) (e : Entry os base s) (v : Val) (fit : i+8 ≤ 1736) :
    Delta (bottom s) i 8 m.read (m.writeSize .q (spot s i) v).read := by
  intro p off
  apply writeN_outside
  intro q hq eq
  change q < 8 at hq
  have room : (atByte (bottom s) i).toNat + 8 ≤ 2^64 := by
    rw [index e.bound (show i < 1736 by omega)]
    have := e.bound
    omega
  exact off (eq.symm ▸ inside room hq)

theorem Fixed.write (f : Fixed s m) (e : Entry os base s) (v : Val) (fit : i+8 ≤ 1680) :
    Fixed s (m.writeSize .q (spot s i) v) :=
  f.next e (stored m s e v (by omega)) fit

theorem Fixed.stable (f : Fixed s m) (e : Entry os base s) : Stable s m := by
  intro p h
  apply f
  unfold within
  rw [show atByte (bottom s) 0 = bottom s from BitVec.add_zero _,e.low]
  rcases h with h|h
  · have := h.1
    unfold stackFree outside at this
    omega
  · have := e.stackLower
    omega

end Quic.Unprotect.X86_64
