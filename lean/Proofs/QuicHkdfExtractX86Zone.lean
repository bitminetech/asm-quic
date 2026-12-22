import Proofs.QuicHkdfExtractX86Branch
import Proofs.QuicHkdfExtractDelta

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

abbrev spot (s : Cpu) (i : Nat) := atByte (bottom s) i

theorem Entry.low (e : Entry os base s) : (bottom s).toNat = s.regs.rsp.toNat - 1224 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le (show (1224 : Val).toNat ≤ s.regs.rsp.toNat from e.stackLower)]
  rfl

theorem Entry.off (e : Entry os base s) : stackFree s a ↔ ¬ within (bottom s) 1232 a := by
  rw [stackFree,outside,within,e.low]
  omega

def Fixed (s : Cpu) (m : Mem) := Delta (bottom s) 0 1176 (spills s 6).read m.read

theorem Fixed.same (f : Fixed s m) (e : Entry os base s) (sep : ¬ within (bottom s) 1232 a) :
    m.read a = s.mem.read a := by
  have ha := e.off.mpr sep
  refine (Delta.outside f e.area.stack (by decide) (by decide) sep).trans
    (prologueAway e 6 (by decide) ?_)
  unfold stackFree outside at ha
  unfold outside
  omega

theorem Fixed.stable (f : Fixed s m) (e : Entry os base s) : Stable s m := by
  intro p hp
  apply f
  rw [within,e.area.stack.index (by decide),e.low]
  rcases hp with h | h
  · have := h.1
    unfold stackFree outside at this
    omega
  · have := e.stackLower
    omega

theorem Fixed.code (f : Fixed s m) (e : Entry os base s) :
    readsImage m.read base (x86Image (win os)) := (f.stable e).code e

theorem Fixed.source (f : Fixed s m) (e : Entry os base s)
    (r : Source (bottom s) 1232 src) (ne : src ≠ 0) (hi : i < 32) :
    m.read (atByte src i) = s.mem.read (atByte src i) :=
  f.same e (r.away ne hi)

theorem Fixed.next (f : Fixed s m) (e : Entry os base s)
    (d : Delta (bottom s) i n m.read l.read) (bound : i+n ≤ 1176) : Fixed s l :=
  Delta.trans f (d.widen e.area.stack (by omega) bound (by omega))

theorem stored (m : Mem) (s : Cpu) (e : Entry os base s) (v : Val) (fit : i+8 ≤ 1232) :
    Delta (bottom s) i 8 m.read (m.writeSize .q (spot s i) v).read := by
  intro p off
  apply writeN_outside
  intro q hq eq
  change q < 8 at hq
  exact off (eq.symm ▸ inside (e.area.stack.segment (i:=i) (by omega) fit) hq)

theorem Fixed.write (f : Fixed s m) (e : Entry os base s) (v : Val) (fit : i+8 ≤ 1176) :
    Fixed s (m.writeSize .q (spot s i) v) :=
  f.next e (stored m s e v (by omega)) fit

theorem wordKept (e : Entry os base s) (d : Delta (bottom s) i n m.read l.read)
    (start : i < 1232) (bound : k+8 ≤ 1232) (apart : i+n ≤ k ∨ k+8 ≤ i) :
    l.readSize .q (spot s k) = m.readSize .q (spot s k) := by
  apply read_word_unchanged
  intro q hq
  change l.read (atByte (atByte (bottom s) k) q) = m.read (atByte (atByte (bottom s) k) q)
  rw [plus]
  exact d.kept e.area.stack start (by omega) (by omega)

theorem headerKept (e : Entry os base s) (d : Delta (bottom s) i n m.read l.read)
    (start : i < 1232) (bound : k+24 ≤ 1232) (apart : i+n ≤ k ∨ k+24 ≤ i)
    (h : Header (m.readSize .q) (spot s k)) : Header (l.readSize .q) (spot s k) := by
  apply h.keep
  intro q hq
  unfold spot
  rw [plus]
  exact wordKept e d start (by omega) (by omega)

structure At (base : Val) (s t : Cpu) (off : Nat) : Prop where
  pc : t.rip = atByte base off
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 848
  salt : t.regs.rbx = s.regs.rdi
  ikm : t.regs.rbp = s.regs.rsi
  dst : t.regs.r12 = s.regs.rdx
  fixed : Fixed s t.mem

end Quic.HkdfExtract.X86_64
