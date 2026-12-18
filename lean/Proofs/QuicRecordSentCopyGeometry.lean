import Proofs.QuicRecordSentHeader

namespace Quic.RecordSent.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)

set_option maxHeartbeats 800000
set_option maxRecDepth 16000

variable {p : Profile} {b : Buffers} {m : Bytes} {x : Input}

def copyArgs (b : Buffers) (p : Profile) (d n : Nat) : Copy.Registered.Public :=
  ⟨b.copy, b.state + BitVec.ofNat 64 d + 24, b.request + 48, b.length p, b.childSP p,
    b.entry + BitVec.ofNat 64 (match p with
    | .linuxArm | .windowsArm | .macosArm => 148
    | .linuxRV => 152
    | _ => 159), n⟩

structure CopyGrant (p : Profile) (b : Buffers) (d n : Nat) : Prop where
  source : inside b.input (copyArgs b p d n).src n
  target : inside b.arena (copyArgs b p d n).dst n
  src : (copyArgs b p d n).src.toNat = b.request.toNat + 48
  dst : (copyArgs b p d n).dst.toNat = b.state.toNat + (d + 24)
  geometry : Copy.Registered.EntryGeometry p (copyArgs b p d n)

theorem Geometry.copyAt (g : Geometry p b) {d n : Nat}
    (srcLen : 48 + 96 ≤ b.input.size) (dstLen : d + 24 + 96 ≤ b.arena.size)
    (aligned : d % 8 = 0) (len : n ≤ 96) : CopyGrant p b d n := by
  have target : (copyArgs b p d n).dst = b.state + BitVec.ofNat 64 (d + 24) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have sn : (copyArgs b p d n).src.toNat = b.request.toNat + 48 := offset_nat g.event srcLen (by decide)
  have dn : (copyArgs b p d n).dst.toNat = b.state.toNat + (d + 24) := by
    rw [target]
    exact offset_nat g.state dstLen (by decide)
  have src : inside b.input (copyArgs b p d n).src n := by
    change b.request.toNat ≤ _ ∧ _ + n ≤ b.request.toNat + b.input.size
    rw [sn]
    omega
  have dst : inside b.arena (copyArgs b p d n).dst n := by
    change b.state.toNat ≤ _ ∧ _ + n ≤ b.state.toNat + b.arena.size
    rw [dn]
    omega
  have member : b.copyCode p ∈ b.images p := by simp [Buffers.images]
  have arg := Geometry.inStack g.length.1
  have ret := Geometry.inStack g.nested
  have stack : b.arena.Disjoint (b.stack p) := g.stateApart (by simp)
  refine ⟨src, dst, sn, dn, subvalid g.event src, subvalid g.state dst, subvalid g.stack arg,
    subvalid g.stack ret, g.executable member, ?_, ?_, g.length.2.2, ?_, ?_, ?_, ?_⟩
  · rw [sn]
    have := g.requestAlign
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


theorem Geometry.copyGrant (g : Geometry p b) (a : Agrees b m x) :
    CopyGrant p b x.record x.refBytes := by
  have := a.valid.recordRange
  have := a.valid.refs
  exact g.copyAt (Nat.le_refl _) (by change _ ≤ b.extent; rw [a.extent]; omega)
    a.valid.recordAligned (by unfold Input.refBytes; omega)

theorem Agrees.smallCount (a : Agrees b m x) : x.refBytes < 2^64 := by
  have := a.valid.refs
  unfold Input.refBytes
  omega

theorem length_cell (g : Geometry p b) : Cell p b (b.length p) :=
  ⟨Geometry.inStack g.length.1,g.length.1,subvalid g.scratch g.length.1,g.length.2.2⟩

theorem copyReturn {l : Put24.Contract.Load p} {c : Calls p} (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) (x : Input) :
    (b.copyBuffers p x).returnPC = continuation c.copy := by
  have offset (p : Profile) : (linkMap p).copy.site + BitVec.ofNat 64 p.callLength =
      (linkMap p).entry + BitVec.ofNat 64 (match p with
        | .linuxArm | .windowsArm | .macosArm => 148
        | .linuxRV => 152
        | _ => 159) := by cases p <;> decide +kernel
  simp only [Buffers.copyBuffers,continuation,c.copy.callIdentity,e.entry,l.entryIdentity,
    link,r.copy.2.1,r.copy.2.2]
  have assoc (u v w : Address) : u + v + w = u + w + v := by ac_rfl
  rw [assoc (linkMap p).copy.site,offset]
  ac_rfl

end Quic.RecordSent.Registered
