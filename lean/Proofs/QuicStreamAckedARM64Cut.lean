import Proofs.QuicStreamAckedARM64Bump
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.StreamAdvance.ARM64 (perm_write8)

private theorem allPerm_write8 (m : Memory) (p : Option Perm → Bool) (a q : Address)
    (v : BitVec 8) (n : Nat) : (m.write8 a v).allPerm p q n = m.allPerm p q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write8, ih]

private theorem readable_write8 (m : Memory) (a q : Address) (v : BitVec 8) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 a v).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, allPerm_write8] at h ⊢
  refine ⟨h.1, ?_⟩
  have noLazy := h.2
  clear h
  induction n generalizing q with
  | zero => simp [Memory.allNoLazyFree]
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at *
    refine ⟨?_, ih _ noLazy.2⟩
    by_cases eq : q = a
    · subst q
      cases raw : m.rawPerm a <;> simp [Memory.isLazyFree, Memory.write8, raw]
    · simpa [Memory.isLazyFree, Memory.write8, eq] using noLazy.1

def cut (a : Invocation os) (m : Memory) := m.write8 (streamPtr a + 200) 5

theorem cut_spec (e : Loaded l a) (m : Memory) :
    MemoryFrame (buffers a).ram.Contains m (cut a m) ∧
      stateBytes (bytes (cut a m)) (buffers a) =
        truncate (stateBytes (bytes m) (buffers a)) (input a).stream := by
  let d := (input a).stream + 200
  let v := streamPtr a + 200
  let p := buffers a
  have pos : inside p.ram v 1 := stream_scope e 200 1 (by decide) (by decide)
  have area : p.ram.Contains v := ⟨pos.1,pos.2⟩
  have loc : v.toNat = p.state.toNat + d := by
    have eq : v = ptr p d := streamAddr a 200
    rw [eq]
    exact offset_nat e.geometry.stateValid (d := d)
      (by change (input a).stream+200+1 ≤ (buffers a).extent;have := slot_fit a;omega)
      (by decide : 0 < 1)
  constructor
  · refine ⟨?_,fun q => perm_write8 _ _ _ _,fun q w ok => readable_write8 _ _ _ _ _ ok⟩
    intro q away
    have ne : q ≠ v := fun eq => away (eq.symm ▸ area)
    change (m.write8 v 5).read8 q = _
    simp [Memory.read8,Memory.write8,ne]
  · have eq : bytes (cut a m) = (Write.mk v.toNat 1 5).apply (bytes m) := by
      funext q
      by_cases fit : q < 2^64
      · let a' := BitVec.ofNat 64 q
        have nat : a'.toNat = q := by simp [a',Nat.mod_eq_of_lt fit]
        rw [← nat,bytes_address]
        simp only [Write.apply]
        split
        next hit =>
          have same : a' = v := BitVec.eq_of_toNat_eq (by omega)
          rw [same,Nat.sub_self]
          change UInt8.ofBitVec ((m.write8 v 5).read8 v) = 5
          simp [Memory.read8,Memory.write8]
        next miss =>
          have ne : a' ≠ v := by intro eq; rw [eq] at miss;omega
          rw [bytes_address]
          change UInt8.ofBitVec ((m.write8 v 5).read8 a') = _
          simp [Memory.read8,Memory.write8,ne]
      · have hi := v.isLt
        simp only [Write.apply,if_neg (by omega : ¬ (v.toNat ≤ q ∧ q < v.toNat+1))]
        unfold bytes Quic.HeapFree.ARM64.bytes
        rw [if_neg fit,if_neg fit]
    rw [eq,loc]
    let buf : Quic.HeapAlloc.Registered.Buffers := ⟨0,p.state,0,0,0,0,p.extent⟩
    exact Quic.HeapAlloc.Registered.relocate_writes (bytes m) buf [⟨d,1,5⟩]

end Quic.StreamAcked.ARM64
