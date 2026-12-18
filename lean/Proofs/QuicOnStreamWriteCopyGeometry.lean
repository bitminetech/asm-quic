import Proofs.QuicOnStreamWriteAllocationGeometry

namespace Quic.OnStreamWrite.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)

set_option maxHeartbeats 800000
set_option maxRecDepth 16000

variable {p : Profile} {b : Buffers} {m : Bytes} {x : Input}

def copyArgs (b : Buffers) (p : Profile) (d n : Nat) : Copy.Registered.Public :=
  ⟨b.copy, b.state + BitVec.ofNat 64 d + 16, b.event + 32, b.request p, b.childSP p,
    b.entry + BitVec.ofNat 64 (match p with
    | .linuxArm | .windowsArm | .macosArm => 192
    | .linuxRV => 158
    | _ => 215), n⟩

structure CopyGrant (p : Profile) (b : Buffers) (d n : Nat) : Prop where
  source : inside b.input (copyArgs b p d n).src n
  target : inside b.arena (copyArgs b p d n).dst n
  src : (copyArgs b p d n).src.toNat = b.event.toNat + 32
  dst : (copyArgs b p d n).dst.toNat = b.state.toNat + (d + 16)
  geometry : Copy.Registered.EntryGeometry p (copyArgs b p d n)

theorem Geometry.copyAt (g : Geometry p b) {d n : Nat}
    (srcLen : 32 + n ≤ b.input.size) (dstLen : d + 16 + n ≤ b.arena.size)
    (aligned : d % 8 = 0) (more : 0 < n) : CopyGrant p b d n := by
  have target : (copyArgs b p d n).dst = b.state + BitVec.ofNat 64 (d + 16) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have src : inside b.input (copyArgs b p d n).src n := inside_offset g.event srcLen more
  have dst : inside b.arena (copyArgs b p d n).dst n := by
    rw [target]
    exact inside_offset g.state dstLen more
  have sn : (copyArgs b p d n).src.toNat = b.event.toNat + 32 := offset_nat g.event srcLen more
  have dn : (copyArgs b p d n).dst.toNat = b.state.toNat + (d + 16) := by
    rw [target]
    exact offset_nat g.state dstLen more
  have member : b.copyCode p ∈ b.images p := by simp [Buffers.images]
  have arg := Geometry.inStack g.request.1
  have ret := Geometry.inStack g.nested
  have stack : b.arena.Disjoint (b.stack p) := g.stateApart (by simp)
  refine ⟨src, dst, sn, dn, subvalid g.event src, subvalid g.state dst, subvalid g.stack arg,
    subvalid g.stack ret, g.executable member, ?_, ?_, g.request.2.2, ?_, ?_, ?_, ?_⟩
  · rw [sn]
    have := g.eventAlign
    omega
  · rw [dn]
    have := g.stateAlign
    omega
  · exact fun v hv hit => g.eventApart (r := b.arena) (by simp)
      v (submem src hit) (submem dst hv)
  · exact fun v hv hit => stack v (submem dst hv) (submem arg hit)
  · exact fun v hv hit => stack v (submem dst hv) (submem ret hit)
  · exact fun v hv hit => g.stateApart (r := b.copyCode p) (by simp [member])
      v (submem dst hv) hit

theorem Geometry.copyGrant (g : Geometry p b) (a : Agrees b m x)
    (room : Space x) (more : 0 < x.count) : CopyGrant p b x.chunk x.count :=
  g.copyAt (by change _ ≤ b.eventSize; rw [a.size]; exact a.valid.payload)
    (by change _ ≤ b.extent; rw [a.extent]; exact room.fits) room.aligned more

end Quic.OnStreamWrite.Registered
