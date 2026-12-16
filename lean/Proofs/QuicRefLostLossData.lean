import Proofs.QuicRefLostLossValid

namespace Quic.RefLost.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamLost.Linked (entry childPC sites Incoming text)
open Quic.StreamLoss.Registered (Loan calleeSize Holds frameSize stackLimit)

set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {z : LossLink d} {orig m : Bytes} {off : Address} {w : Loan}
variable {q : StreamLost.Request} {a : Input orig p}

theorem Bound.lossLoaded (b : Bound d p) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (image pr))
    (same : ∀ v : Address, m v.toNat = UInt8.ofBitVec (read v))
    (body : Holds m (streamText d) (text pr)) (z : LossLink d) (off : Address) :
    StreamLoss.Registered.Loaded (streamBuffers z p off) (streamSite pr) (d.load .stream) z.ranges m := by
  obtain ⟨origin,addr,site,ok⟩ := streamFacts pr
  obtain ⟨valid,_,_,bytes⟩ := b.covered g .stream im _ ok
  refine ⟨rfl,rfl,(d.destination _).trans origin,site,(d.call _).trans addr,z.slide,z.callee,z.nested,rfl,
    ⟨rfl,?_⟩,body⟩
  intro i hi
  let r := (streamBuffers z p off).entryText pr (streamSite pr)
  have pos : (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i :=
    offset_nat (b.streamSetup z off).2.1 (by change i+1 ≤ (streamSite pr).window.length;omega) (by decide : 0 < 1)
  change m (r.base.toNat+i) = _
  rw [← pos,same,show r.base = _ from (b.streamSetup z off).1,bytes i hi]
  rfl

structure Handoff (z : LossLink d) (a : Input orig p) (q : StreamLost.Request)
    (m : Bytes) (off : Address) (w : Loan) : Prop where
  transfer : Transfer pr a q m off
  geo : Geometry pr p
  valid : StreamLoss.Registered.Valid pr (streamBuffers z p off) (streamSite pr) w
  loaded : StreamLoss.Registered.Loaded (streamBuffers z p off) (streamSite pr) (d.load .stream) z.ranges m

namespace Handoff
variable (h : Handoff z a q m off w)
include h

theorem stateNat :
    (streamBuffers z p off).state.toNat = p.state.toNat+off.toNat :=
  h.transfer.slot h.geo

theorem state :
    StreamLost.stateAt m (streamBuffers z p off).state.toNat = StreamLost.stateAt (stateBytes orig p) off.toNat := by
  rw [h.stateNat]
  exact h.transfer.sameState

theorem ranges :
    RangesRemove.count m ((streamBuffers z p off).state.toNat+128) ≤ 4 ∧
    RangesAdd.wellFormed (RangesAdd.active m ((streamBuffers z p off).state.toNat+128)) := by
  rw [h.stateNat]
  exact h.transfer.eligible

def data : StreamLoss.Registered.Data pr :=
  ⟨streamBuffers z p off,streamSite pr,w,d.load .stream,z.ranges,h.valid,m,
    StreamLost.stateAt (stateBytes orig p) off.toNat,q,h.loaded,h.state,h.transfer.params,
    by rw [h.transfer.range];exact loss_ordered _ _,
    by rw [h.transfer.range];exact loss_fin _ _,h.ranges.1,h.ranges.2⟩

theorem effect :
    View p (stateBytes h.data.output p) (update (stateBytes orig p) (request orig p)) := by
  change View p (stateBytes (StreamLost.update m (streamBuffers z p off).state.toNat
    (StreamLost.stateAt (stateBytes orig p) off.toNat) q) p) _
  rw [h.stateNat]
  exact h.transfer.effect

end Handoff
end Quic.RefLost.Registered
