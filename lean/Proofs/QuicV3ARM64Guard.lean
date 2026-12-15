import Proofs.QuicV3ARM64Exit

namespace Quic.V3.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

theorem empty (h : Ready c s vs (k+1) i) (endAt : i = c.d.a.stop) :
    ∃ t, Route c s (blocks c.d.a).empty t ∧ ReturnedWith (model os) c t 2 := by
  have path := cursorTest h.toLive h.pc h.pos h.stop
  have ge : (num c.d.a.stop).toNat ≤ (num i).toNat := by rw [endAt];exact Nat.le_refl _
  rw [if_pos ge] at path
  obtain ⟨t,last,out,_⟩ := reject (h.toLive.checkedAt (num i) (num c.d.a.stop) (atByte c.d.a.entry 112)) rfl
  exact ⟨t,path.append last,out⟩

theorem present (h : Ready c s vs (k+1) i) (ok : i < c.d.a.stop) :
    ∃ t, Route c s [ev c.d.a 12,ev c.d.a 16] t ∧
      Loop c t vs (k+1) i ∧ t.pc = atByte c.d.a.entry 20 := by
  have path := cursorTest h.toLive h.pc h.pos h.stop
  have lt : ¬ (num c.d.a.stop).toNat ≤ (num i).toNat := by
    have cap := c.d.cap
    simp only [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap,Nat.mod_eq_of_lt (Nat.lt_trans ok cap)]
    omega
  rw [if_neg lt] at path
  exact ⟨_,path,⟨h.toLive.checkedAt _ _ _,h.len,h.low,h.high,h.packet,h.stop,h.output,h.left,h.pos⟩,rfl⟩

end Quic.V3.ARM64
