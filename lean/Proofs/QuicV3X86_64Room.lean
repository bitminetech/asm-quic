import Proofs.QuicV3X86_64Width

namespace Quic.V3.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

theorem reached (h : Ready c s vs (k+1) i) (ok : i < c.d.a.stop) :
    ∃ t, Route c s [ev c.d.a 13, ev c.d.a 16, load c.d.a 18 (c.d.a.byte i) 1, ev c.d.a 23, ev c.d.a 26, ev c.d.a 29, ev c.d.a 35, ev c.d.a 38, ev c.d.a 41] t ∧
      Selected c t vs (k+1) i ∧ t.rip = atByte c.d.a.entry 44 := by
  obtain ⟨u,path,ready,pc⟩ := present h ok
  obtain ⟨byteRun,got,atBytePC⟩ := headByte ready pc ok
  obtain ⟨v,last,out,next⟩ := select got atBytePC rfl
  exact ⟨v,(path.append byteRun).append last,out,next⟩

theorem room (c : Call os) (i : Nat) (ok : i ≤ c.d.a.stop) :
    (num c.d.a.stop - num i).toNat < (num (width c i)).toNat ↔ c.d.a.stop < i + width c i := by
  have cap := c.d.cap
  have bound : width c i ≤ 8 := (size _ _ _).2
  simp only [num,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap,
    Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (show width c i < 2^64 by omega)]
  omega

theorem shortRun (h : Ready c s vs (k+1) i) (ok : i < c.d.a.stop)
    (bad : c.d.a.stop < i + width c i) :
    ∃ t, Route c s ((blocks c.d.a).short i) t ∧ ReturnedWith (model os) c t 2 := by
  obtain ⟨u,path,out,pc⟩ := reached h ok
  have test := roomTest out.toLive pc out.avail out.span
  have lt := (room c i h.high).mpr bad
  rw [if_pos lt] at test
  obtain ⟨t,last,result,_⟩ := reject (out.toLive.checkedAt (num c.d.a.stop - num i) (num (width c i)) (atByte c.d.a.entry 99)) rfl
  exact ⟨t,(path.append test).append last,result⟩

theorem enough (h : Ready c s vs (k+1) i) (fits : i + width c i ≤ c.d.a.stop) :
    ∃ t, Route c s [ev c.d.a 13, ev c.d.a 16, load c.d.a 18 (c.d.a.byte i) 1, ev c.d.a 23, ev c.d.a 26, ev c.d.a 29, ev c.d.a 35, ev c.d.a 38, ev c.d.a 41, ev c.d.a 44, ev c.d.a 47] t ∧ Selected c t vs (k+1) i ∧ t.rip = atByte c.d.a.entry 49 := by
  have pos : 1 ≤ width c i := (size _ _ _).1
  obtain ⟨u,path,out,pc⟩ := reached h (by omega)
  have test := roomTest out.toLive pc out.avail out.span
  have ge := mt (room c i h.high).mp (Nat.not_lt.mpr fits)
  rw [if_neg ge] at test
  exact ⟨_,path.append test,⟨⟨out.toLive.checkedAt _ _ _,h.len,h.low,h.high,out.packet,out.stop,
    out.output,out.left,out.pos⟩,out.first,out.span,out.avail⟩,rfl⟩

end Quic.V3.X86_64
