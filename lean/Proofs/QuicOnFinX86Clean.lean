import Proofs.QuicOnFinX86Loop
namespace Quic.OnFin.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {link : LinkProfile}

structure Clean (s : Cpu) (m : Mem) : Prop where
  stable : Stable s m
  frame : Outside (bottom s) 2000 s.mem.read m.read

theorem Clean.write (c : Clean s m) (e : Entry os base s) (lo : 7 ≤ i) (hi : i ≤ 22)
    (v : Val) : Clean s (m.writeSize .q (spillAddress s i) v) := by
  constructor
  · intro a ha
    refine Eq.trans ?_ (c.stable a ha)
    apply writeN_outside
    intro j hj eq
    change j < 8 at hj
    have h := (e.apart ha).2
    have := e.stackLower
    subst a
    rw [within,e.low,slotByte e (by omega) hj] at h
    omega
  · intro a ha
    refine Eq.trans ?_ (c.frame a ha)
    apply writeAway e _ _ _ (by omega) (by omega)
    rw [within,e.low] at ha
    unfold outside
    omega

def countMem (s : Cpu) (m : Mem) := m.writeSize .q (s.regs.rsp-72) 32

def compareMem (base : Val) (s : Cpu) (m : Mem) :=
  (countMem s m).writeSize .q (s.regs.rsp-176) (base+163)

theorem Clean.count (c : Clean s m) (e : Entry os base s) : Clean s (countMem s m) :=
  c.write e (i:=9) (by decide) (by decide) 32

theorem Clean.compare (c : Clean s m) (e : Entry os base s) (base : Val) :
    Clean s (compareMem base s m) :=
  (c.count e).write e (i:=22) (by decide) (by decide) (base+163)

theorem compareCount (e : Entry os base s) :
    (compareMem base s m).readSize .q (s.regs.rsp-72) = 32 := by
  exact (read_other_word e (countMem s m) (base+163) (i:=9) (k:=22)
    (by decide) (by decide) (by decide)).trans (read_write_word _ _ _)

theorem compareKeep (e : Entry os base s)
    (a : Val) (lo : s.regs.rsp.toNat-136 ≤ a.toNat) (hi : a.toNat < s.regs.rsp.toNat-72) :
    (compareMem base s m).read a = m.read a := by
  have lower := e.stackLower
  unfold compareMem countMem
  refine Eq.trans (b := (countMem s m).read a) ?_ ?_
  · exact wordFrame (countMem s m) (s.regs.rsp-176) (base+163) (by
      have h : (s.regs.rsp-176).toNat = s.regs.rsp.toNat-176 := slotIndex e (i:=176) (by decide)
      rw [h];have := e.stackUpper;omega) _ (by
      have h : (s.regs.rsp-176).toNat = s.regs.rsp.toNat-176 := slotIndex e (i:=176) (by decide)
      rw [within,h];omega)
  · exact wordFrame m (s.regs.rsp-72) 32 (by
      have h : (s.regs.rsp-72).toNat = s.regs.rsp.toNat-72 := slotIndex e (i:=72) (by decide)
      rw [h];have := e.stackUpper;omega) _ (by
      have h : (s.regs.rsp-72).toNat = s.regs.rsp.toNat-72 := slotIndex e (i:=72) (by decide)
      rw [within,h];omega)

theorem compareValue (e : Entry os base s) (r : Ready base s t 32)
    (ok : length (pointers base s) = 32) :
    mask (Quic.Equal.reference (compareMem base s t.mem).read
      (s.regs.rsp-104) (s.regs.rsp-136) 32).2 =
    status (pointers base s) (count s) s.mem.read := by
  have lower := e.stackLower
  apply checked ok
  · apply collect_eq
    intro j hj
    refine Eq.trans (compareKeep e _ ?_ ?_) (r.copied j hj) <;>
      rw [wireIndex e hj,e.low] <;> omega
  · refine (collect_eq ?_).trans r.mac
    intro j hj
    apply compareKeep e <;> rw [indexNat e.room.bound hj,e.scratch,e.low] <;> omega

end Quic.OnFin.X86_64
