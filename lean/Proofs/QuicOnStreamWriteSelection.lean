import Proofs.QuicOnStreamWriteScope

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)

variable {p : Profile} {b : Buffers} {x : Input} {m : Bytes}

theorem mask (v : Address) :
    v &&& 2064 ≠ 0 ↔ v.getLsbD 4 ∨ v.getLsbD 11 := by
  have pat : ∀ i : Fin 64, (2064#64).getLsbD i.val = decide (i.val = 4 ∨ i.val = 11) := by
    decide +kernel
  constructor
  · intro neq
    apply Classical.byContradiction
    intro no
    apply neq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have key : (2064 : Address).getLsbD i = decide (i = 4 ∨ i = 11) := pat ⟨i,hi⟩
    rw [BitVec.getLsbD_and,key]
    by_cases which : i = 4 ∨ i = 11
    · simp at no
      rcases which with rfl | rfl
      · simpa using no.1
      · simpa using no.2
    · simp only [which,decide_false,Bool.and_false]; simp
  · rintro (h|h) eq
    · have test := congrArg (fun w : Address => w.getLsbD 4) eq
      dsimp only at test
      rw [BitVec.getLsbD_and,h] at test
      exact Bool.noConfusion (show true = false from test)
    · have test := congrArg (fun w : Address => w.getLsbD 11) eq
      dsimp only at test
      rw [BitVec.getLsbD_and,h] at test
      exact Bool.noConfusion (show true = false from test)

def streamPtr (b : Buffers) (x : Input) := b.state + x.offset
def flagAt (b : Buffers) (x : Input) := streamPtr b x + 48

theorem Agrees.slot (h : Agrees b m x) (nz : x.offset ≠ 0) :
    x.slot + 352 ≤ b.extent ∧ x.slot % 8 = 0 := by
  obtain ⟨heap,owner⟩ := h.valid.owner nz
  have bound : x.slot + 352 ≤ heap.start := owner.slot.beforeHeap
  have := heap.containsHeap.2
  rw [h.extent]
  exact ⟨by omega,owner.slot.aligned⟩

theorem Agrees.field (h : Agrees b m x) (g : Geometry p b) (nz : x.offset ≠ 0)
    (d : Nat) (small : d + 8 ≤ 352) (aligned : d % 8 = 0) :
    let v := streamPtr b x + BitVec.ofNat 64 d
    inside b.arena v 8 ∧ v.toNat % 8 = 0 ∧
    wordAt m v = BitVec.ofNat 64 (readLE x.arena (x.slot+d) 8) := by
  dsimp only
  obtain ⟨sz,al⟩ := h.slot nz
  have fit : x.slot+d+8 ≤ b.extent := by omega
  have eq : streamPtr b x + BitVec.ofNat 64 d = b.state + BitVec.ofNat 64 (x.slot+d) := by
    rw [streamPtr,Input.slot,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]
  rw [eq]
  refine ⟨inside_offset g.state fit (by decide),?_,congrArg (BitVec.ofNat 64)
    (h.stateRead g fit (by decide))⟩
  have pos : (b.state + BitVec.ofNat 64 (x.slot+d)).toNat =
      b.state.toNat + (x.slot+d) := offset_nat g.state fit (by decide)
  have := g.stateAlign
  omega

theorem Agrees.flag (h : Agrees b m x) (g : Geometry p b) (nz : x.offset ≠ 0) :
    inside b.arena (flagAt b x) 8 ∧ (flagAt b x).toNat % 8 = 0 ∧
    wordAt m (flagAt b x) = x.flags :=
  h.field g nz 48 (by decide) (by decide)

theorem Agrees.eventBound (h : Agrees b m x) : x.eventSize < 2^64 := by
  rw [← h.valid.size]
  exact StreamDropRx.readLE_bound _ _ 8

theorem Agrees.count_nat (h : Agrees b m x) : (BitVec.ofNat 64 x.count).toNat = x.count := by
  rw [Input.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (StreamDropRx.readLE_bound x.event 24 8)]

theorem Agrees.count (h : Agrees b m x) (g : Geometry p b) :
    inside b.input (b.event + 24) 8 ∧ (b.event + 24).toNat % 8 = 0 ∧
    wordAt m (b.event + 24) = BitVec.ofNat 64 x.count := by
  have pos : (b.event + 24).toNat = b.event.toNat + 24 :=
    offset_nat g.event (d := 24) (w := 8) (h.room) (by decide)
  have := g.eventAlign
  refine ⟨inside_offset g.event (d := 24) (h.room) (by decide),by omega,?_⟩
  rw [wordAt,pos,← read_view]
  exact congrArg (BitVec.ofNat 64) (Mirror.read h.event 24 8 h.room)

end Quic.OnStreamWrite.Registered
