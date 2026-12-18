import Proofs.QuicOnStreamFrameFields

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {m : Bytes} (r : Resources b m)

abbrev conn := r.peer.layout.base.conn

def connection := b.state + BitVec.ofNat 64 (conn r)

def limitBuffers (p : Profile) : RxLimits.Buffers :=
  ⟨pointer r, connection r, b.limitArgs p, b.output⟩

def limitKey (p : Profile) : RxLimits.Public :=
  ⟨b.limitsEntry, b.limitsResume p, b.childSP p, limitBuffers r p,
    credit (resolved r).arena (conn r) (resolved r).offset, declaration r.size⟩

theorem connectionBounds (nz : (resolved r).offset ≠ 0) :
    conn r + 2520 ≤ (resolved r).offset ∧ conn r % 8 = 0 := by
  obtain ⟨i,_,hit,_⟩ := PeerStream.Registered.resolvedSlot r.peer nz
  have owner := r.peer.input.bounds.ownerBound
  unfold resolved
  rw [hit]
  simp only [conn, StreamFree.Layout.conn, StreamFree.Layout.slot, StreamFree.Layout.table,
    ConnAt.slotOffset, ConnAt.stride, ConnAt.tableOffset, StreamAt.tableOffset,
    StreamAt.slotOffset, StreamAt.stride]
  omega

variable (g : Geometry p b) (nz : (resolved r).offset ≠ 0)
include g nz

theorem connectionNat :
    (connection r).toNat = b.state.toNat + conn r := by
  have := (connectionBounds r nz).1
  have := (selected_bounds r nz).1
  exact offset_nat (r := b.arena) (d := conn r) (w := 2520) g.state
    (by change _ ≤ b.extent; omega) (by decide)

theorem pointerNat :
    (pointer r).toNat = b.state.toNat + (resolved r).offset := by
  exact offset_nat (r := b.arena) (d := (resolved r).offset) (w := 352) g.state
    (selected_bounds r nz).1 (by decide)

theorem slotIn : inside b.arena (pointer r) 352 := by
  have := (selected_bounds r nz).1
  simp only [inside,Buffers.arena,pointerNat r g nz]
  omega

theorem connIn : inside b.arena (connection r) 2520 := by
  have := (connectionBounds r nz).1
  have := (selected_bounds r nz).1
  simp only [inside,Buffers.arena,connectionNat r g nz]
  omega

theorem slotsDisjoint :
    (limitBuffers r p).streamRegion.Disjoint (limitBuffers r p).connectionRegion := by
  intro v hs hc
  have := (connectionBounds r nz).1
  change (pointer r).toNat ≤ v.toNat ∧ v.toNat < (pointer r).toNat + 352 at hs
  change (connection r).toNat ≤ v.toNat ∧ v.toNat < (connection r).toNat + 2520 at hc
  rw [pointerNat r g nz] at hs
  rw [connectionNat r g nz] at hc
  omega

omit nz in
theorem argsArea : inside (b.stack p) (b.args p) 32 ∧
    (b.fp p).toNat ≤ (b.args p).toNat ∧ (b.args p).toNat % 8 = 0 := by
  let d := match p with
    | .linuxArm | .macosArm | .windowsArm => 96
    | .linuxRV => 112
    | _ => 0
  have h := g.slot (v := b.args p) (n := 32) (d := d) rfl
    (by cases p <;> simp [d, frame]) (by decide) (by cases p <;> simp [d, frame])
  exact ⟨Geometry.inStack h.1,by rw [h.2.1]; omega,h.2.2⟩

omit nz in
theorem receiveArea : inside (b.stack p) (b.limitArgs p) 16 ∧
    (b.fp p).toNat ≤ (b.limitArgs p).toNat ∧ (b.limitArgs p).toNat % 8 = 0 := by
  let d := match p with
    | .linuxArm | .macosArm | .windowsArm => 96
    | .linuxRV => 112
    | _ => 16
  have eq : b.limitArgs p = b.fp p + BitVec.ofNat 64 d := by
    unfold Buffers.limitArgs Buffers.args
    rw [BitVec.add_assoc]
    cases p <;> rfl
  have h := g.slot (n := 16) (d := d) eq
    (by cases p <;> simp [d, frame]) (by decide) (by cases p <;> simp [d, frame])
  exact ⟨Geometry.inStack h.1,by rw [h.2.1]; omega,h.2.2⟩

omit nz in
theorem limitReturnIn : inside (b.code p) (b.limitsResume p) (if p.stack = 8 then 1 else 4) := by
  unfold Buffers.limitsResume
  apply Quic.HeapAlloc.Registered.inside_offset (r := b.code p)
  · exact g.code
  · change _ ≤ (fetchImage p).length
    cases p <;> decide +kernel
  · split <;> decide

end Quic.OnStreamFrame.Registered
