import Proofs.QuicOnClientHelloDeferred
import Proofs.QuicTPReadData

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Profile)
open TPRead.Registered (extent Valid context state octets cid after publish prefix_state)
open Quic.StreamFree.Registered (submem)

set_option maxHeartbeats 3000000

def SameRecord (m t : Bytes) := ∀ i < extent, m i = t i

variable {p : Profile} {b : Buffers} {m t : Bytes}

theorem Unpublished.record (h : Unpublished p b m t) (g : Geometry p b) :
    SameRecord (view t b.connection) (view m b.connection) := by
  intro i hi
  let v := b.connection + BitVec.ofNat 64 i
  have pos : v.toNat = b.connection.toNat + i :=
    Quic.HeapAlloc.Registered.offset_nat g.record (show i + 1 ≤ extent by omega) (by decide)
  have hit : b.record.Contains v := by simp only [Region.Contains,Buffers.record,pos]; omega
  unfold view
  rw [← pos]
  exact h v (fun hs => g.recordApart (r := b.stack p) (by simp) _ hit
    (submem (Geometry.scratchStack p b) hs))
    (fun ha => g.recordApart (r := b.staging) (by simp) _ hit ha)

theorem SameRecord.word (h : SameRecord m t) (a : Nat) (ha : a ≤ 2112) :
    readLE m a 8 = readLE t a 8 := by
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  exact h _ (by unfold extent; omega)

theorem SameRecord.identity (h : SameRecord m t) (a : Nat) (ha : a ≤ 296) :
    cid m a = cid t a := by
  rw [cid,cid,h.word a (by omega)]
  unfold octets
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range,CidPut.wireLimit] at hi
  exact h _ (by unfold extent; omega)

theorem SameRecord.ctx (h : SameRecord m t) : context m = context t := by
  rw [context,context,h.word 16 (by decide),h.word 72 (by decide),
    h.identity 232 (by decide),h.identity 264 (by decide),h.identity 296 (by decide)]

theorem SameRecord.valid (h : SameRecord m t) (ok : Valid t) : Valid m := by
  constructor
  · rw [h.word 16 (by decide)];exact ok.role
  · rw [h.word 264 (by decide)];exact ok.initial
  · rw [h.ctx,h.word 232 (by decide)];exact ok.original
  · rw [h.ctx,h.word 296 (by decide)];exact ok.retry

theorem SameRecord.applyReader (h : SameRecord m t) (wire : TPRead.Wire) :
    SameRecord (after m wire) (after t wire) := by
  intro i hi
  rw [after,after,h.ctx]
  cases TPRead.parse (context t) (wire.length / 2) {} wire with
  | none => exact h _ hi
  | some q =>
    simp only [publish,prefix_state h,h i hi]

end Quic.OnClientHello.Registered
