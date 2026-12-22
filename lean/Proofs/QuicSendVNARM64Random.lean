import Proofs.QuicSendVNARM64Nested
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
open Crypto.ARM64.Imported

theorem randomEntry (e : Entry os base s) (h : Drawing base s t) :
    Quic.Random.ARM64.Entry (randomPC base) (disp os) t := by
  have g := e.geometry
  have sp : t.sp.toNat = s.sp.toNat-144 := by rw [h.sp,stackNat e]
  have room := e.room
  have dst : Quic.Random.ARM64.dst t = (data s).slot+64 := h.dst
  have copy : Quic.Random.ARM64.copyPC (randomPC base) = copyPC base := by
    unfold Quic.Random.ARM64.copyPC randomPC copyPC;bv_omega
  have buf : (Quic.Random.ARM64.buf t).toNat = t.sp.toNat-208 := minusNat _ 208 (by omega)
  have low : (t.sp-624).toNat = t.sp.toNat-624 := minusNat _ 624 (by omega)
  have digest : (Quic.Random.ARM64.digestPtr t).toNat = t.sp.toNat-144 := by
    change (offset (Quic.Random.ARM64.buf t) 64).toNat = _
    rw [offsetNat _ _ (by omega),buf];omega
  refine ⟨h.pc,h.live,stackAlign e h.sp,by omega,?_,?_,?_,?_,?_,?_,e.randomEnd,h.code e,
    fun i hi => h.clear e (e.randomFree i hi),by cases os <;> decide +kernel,e.shaExtent,?_,
    fun a ha => h.clear e (e.shaFree a ha),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (reg t 27).toNat+264 ≤ _
    rw [h.node];exact g.node.bound
  · rw [h.key];exact g.keySlice.bound
  · rw [h.key,g.keyNat];have := g.nodeAlign;omega
  · rw [dst,h.countNat];exact h.ready.slot.dstEnd
  · rw [h.key]
    intro a ha
    have hit := g.keySlice.allowedAt a ha
    refine ⟨h.safe e hit.1,?_⟩
    rw [Quic.Random.ARM64.away,dst,h.countNat]
    exact h.ready.slot.dstFree hit.2.1
  · rw [dst,h.countNat]
    exact fun a ha => h.safe e (h.ready.slot.dstSlice.allowedAt a ha).1
  · apply codeLoaded_of_cells e.shaLoaded
    intro i hi
    rw [program_code_length] at hi
    exact h.ready.stable.clearRead e (e.shaFree _ (caller_region_contains_offset
      (callerImage (shaPC os base)) e.shaExtent i hi))
  · rw [copy];exact e.copyExtent
  · rw [copy];exact h.ready.stable.copy e
  · rw [copy];exact fun i hi => h.clear e (e.copyFree i hi)
  · intro i hi
    change t.mem.canWrite (offset (t.sp-BitVec.ofNat 64 112) (8*i)) 8 = true
    rw [nestedOffset _ 112 _ (by decide)]
    exact (h.localAccess e (by omega)).2
  · intro i hi
    change t.mem.canRead (offset (t.sp-BitVec.ofNat 64 112) (8*i)) 8 = true
    rw [nestedOffset _ 112 _ (by decide)]
    exact (h.localAccess e (by omega)).1
  · intro i hi
    change t.mem.canWrite (offset (t.sp-BitVec.ofNat 64 208) (8*i)) 8 = true
    rw [nestedOffset _ 208 _ (by decide)]
    exact (h.localAccess e (by omega)).2
  · intro i hi
    rw [h.key]
    exact h.ready.stable.keep.readable _ _ (e.keyRead (8*i) 8 (by omega))
  · rw [h.counter,writable h.ready.stable.keep];exact e.ctrWrite
  · intro a ha
    unfold Native.inside at ha
    exact (h.access e a (by omega) (by omega)).1
  · intro a ha
    unfold Native.inside at ha
    exact (h.access e a (by omega) (by omega)).1
  · intro a ha
    unfold Native.inside at ha
    exact (h.access e a (by omega) (by omega)).2
  · intro a ha
    unfold Native.inside at ha
    exact (h.access e a (by omega) (by omega)).2
  · intro i k hi
    have atDigest : offset (Quic.Random.ARM64.digestPtr t) i = offset (t.sp-624) (480+i) := by
      rw [Quic.Random.ARM64.digestPtr,Quic.Random.ARM64.buf]
      simp only [offset,BitVec.ofNat_add,← BitVec.add_assoc]
      congr 1;bv_omega
    rw [atDigest];exact (h.localAccess e (by omega)).1
  · rw [dst,h.countNat]
    intro i k hi
    change t.mem.canWrite (offset (offset (data s).slot 64) i) k = true
    rw [plus];exact h.ready.permit e (by have := h.ready.slot.low;omega)

#print axioms randomEntry
end Quic.SendVN.ARM64
