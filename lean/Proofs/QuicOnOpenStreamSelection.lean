import Proofs.QuicOnOpenStreamScope

namespace Quic.OnOpenStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)

variable {p : Profile} {b : Buffers} {x : Input} {m : Bytes}

def stateFlag (x : Input) : Address := BitVec.ofNat 64 (readLE x.arena (x.offset.toNat+8) 8)
def flagAt (b : Buffers) (x : Input) := b.state + x.offset + 8

theorem flag_ok (nz : x.offset ≠ 0) : stateFlag x = 2 ↔ x.Active := by
  have bound : readLE x.arena (x.offset.toNat+8) 8 < 2^64 := StreamDropRx.readLE_bound _ _ 8
  constructor
  · intro h
    have val := congrArg BitVec.toNat h
    rw [stateFlag,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at val
    exact ⟨nz,val⟩
  · intro h
    rw [stateFlag,h.2]
    rfl

theorem Agrees.flag (h : Agrees b m x) (g : Geometry p b) (nz : x.offset ≠ 0) :
    inside b.arena (flagAt b x) 8 ∧ (flagAt b x).toNat % 8 = 0 ∧
    wordAt m (flagAt b x) = stateFlag x := by
  have size := h.size
  obtain ⟨ix,addr⟩ := h.valid.matched nz
  change x.offset.toNat = 1480 + Slot.index x.handle * 2520 at addr
  have fit : (x.offset.toNat+8)+8 ≤ b.extent := by omega
  have eq : flagAt b x = b.state + BitVec.ofNat 64 (x.offset.toNat + 8) := by
    rw [flagAt,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]
    rfl
  rw [eq]
  refine ⟨inside_offset g.state fit (by decide),?_,congrArg (BitVec.ofNat 64)
    (h.stateRead g fit (by decide))⟩
  have pos : (b.state + BitVec.ofNat 64 (x.offset.toNat+8)).toNat =
      b.state.toNat + (x.offset.toNat+8) := offset_nat g.state fit (by decide)
  have := g.stateAlign
  omega

theorem Agrees.tag (h : Agrees b m x) (g : Geometry p b) :
    inside b.input (b.event + 24) 8 ∧ (b.event + 24).toNat % 8 = 0 ∧
    wordAt m (b.event + 24) = BitVec.ofNat 64 x.tag := by
  have pos : (b.event + 24).toNat = b.event.toNat + 24 :=
    offset_nat g.event (d := 24) (w := 8) (by change 24+8 ≤ 32;decide) (by decide)
  have := g.eventAlign
  refine ⟨inside_offset g.event (d := 24) (by change 24+8 ≤ 32;decide) (by decide),by omega,?_⟩
  rw [wordAt,pos,← read_view]
  exact congrArg (BitVec.ofNat 64) (Mirror.read h.event 24 8 (by decide))

end Quic.OnOpenStream.Registered
