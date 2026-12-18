import Proofs.QuicOnStreamWriteResetGeometry

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamDrop.Registered (rxWord stackWritable)

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

variable {p : Profile} {b : Buffers}


set_option maxHeartbeats 5000000 in
theorem reset_window (p : Profile) :
    let pair := resetSite p
    ∀ op ∈ pair.1 ++ [(pair.2.site, pair.2.call ++ pair.2.next)],
      let d := (op.1 - (linkMap p).entry).toNat
      d + op.2.length ≤ (fetchImage p).length ∧ 0 < op.2.length ∧
      ((fetchImage p).drop d).take op.2.length = op.2 := by
  cases p <;> decide +kernel

theorem Geometry.resetBinding {l : Load p} {c : Calls p}
    (g : Geometry p b) (resolved : Resolved l c b) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) {read : Address → BitVec 8}
    (code : readsImage read b.entry (fetchImage p)) :
    StreamResetLocal.Registered.callerBinding c.reset (b.resetBuffers p) read := by
  have rf := g.resetFrames
  refine ⟨resolved.identities.2.2, resetSite p, (reset_site p).1,
    resolved.reset.2.1.trans (reset_site p).2.1.symm, ?_⟩
  intro op live
  let d := (op.1 - (linkMap p).entry).toNat
  have ok := reset_window p op live
  have size : d + op.2.length ≤ (fetchImage p).length := ok.1
  have pc : op.1 + c.reset.slide = b.entry + BitVec.ofNat 64 d := by
    unfold d
    rw [loc.entry, l.entryIdentity, caller, resolved.reset.2.2, BitVec.ofNat_toNat]
    rw [BitVec.add_comm (linkMap p).entry, BitVec.add_assoc, BitVec.setWidth_eq,
      BitVec.add_comm (linkMap p).entry, BitVec.sub_add_cancel,
      BitVec.add_comm]
  have fit : inside (b.code p) (op.1 + c.reset.slide) op.2.length := by
    rw [pc]
    exact inside_offset g.code size ok.2.1
  have mem : b.code p ∈ b.images p := by simp [Buffers.images]
  refine ⟨subvalid g.code fit, fun v hit k => g.arenaText mem v hit (submem fit k),
    fun v hit k => g.stackText rf.reset mem v hit (submem fit k),
    fun v hit k => g.stackText rf.drop mem v hit (submem fit k),
    fun v hit k => g.stackText rf.receive mem v hit (submem fit k), ?_⟩
  intro i hi
  have eq : ((fetchImage p).drop d).take op.2.length = op.2 := ok.2.2
  have hit := congrArg (fun bs : List UInt8 => bs[i]?) eq
  simp only [List.getElem?_take, if_pos hi, List.getElem?_drop, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show d + i < (fetchImage p).length by omega),
    Option.some.injEq] at hit
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, code (d+i) (by omega), hit]

end Quic.OnStreamWrite.Registered
