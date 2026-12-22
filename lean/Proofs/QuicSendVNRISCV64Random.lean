import Proofs.QuicSendVNRISCV64Separate
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

theorem randomEntry (e : Entry p base s perm) (h : Draw p base s t) :
    Quic.Random.RISCV64.Entry p (randomPC base) t perm := by
  have sl := e.geometry.slot h.reserved.room
  have low := e.lower
  have bound := e.extent
  have al := e.aligned
  have sp := e.spAligned
  refine ⟨h.pc,randomAligned e,?_,?_,?_,?_,h.held.init trivial,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    fun i => h.outerSep e,?_,fun i => h.counterSep e,fun i => h.dstSep e,?_,?_,
    fun _ f => e.controls _ (h.lift e f),fun _ f => e.randomFetch _ (h.lift e f),
    fun _ f => e.readProfile _ (h.lift e f),
    fun _ f a n ok => e.reads _ (h.lift e f) a n (h.read e ok),
    fun _ f a n ok => e.stores _ (h.lift e f) a n (h.write e ok),
    e.shaAlign,e.shaEnd,?_,?_,fun i => h.digestSep e,
    fun _ f => e.lease t h.sp h.frame _ (h.lift e f)⟩
  · rw [randomNat e];omega
  · rw [randomNat e];have := e.before;omega
  · intro i hi
    exact (congrArg (fun z : Option (BitVec 8) => z.getD 0)
      (h.frame.2 _ (e.randomCode i hi))).trans (e.randomImage i hi)
  · exact fun i hi hit => e.randomCode i hi (h.scope e hit)
  · rw [h.sp];exact h.held.sp
  · rw [h.node];exact h.held.node
  · rw [h.dst];exact h.arg
  · rw [h.count];exact h.len
  · rw [h.sp,stackNat e];omega
  · rw [h.sp,stackNat e];omega
  · rw [h.link,show (base+188).toNat = base.toNat+188 from offset_nat base 188 (by omega)];omega
  · rw [h.node];exact e.geometry.node.bound
  · rw [h.key];exact e.geometry.keySlice.bound
  · rw [h.key];exact alignedOffset _ e.geometry.nodeAlign 224 (by decide)
  · rw [h.dst,h.size];exact sl.dstEnd
  · intro i hi hit
    rw [h.key] at hit
    exact e.clear (e.geometry.keyFree hi) (h.scope e hit)
  · intro a b n ok i hi eq
    exact e.unique _ _ (writeScoped p (h.write e ok) hi) eq
  · intro a n ok
    exact e.contiguous _ _ (h.write e ok)
  · intro i hi
    exact (congrArg (fun z : Option (BitVec 8) => z.getD 0)
      (h.frame.2 _ (e.shaSep i hi))).trans (e.shaLoaded i hi)
  · exact fun i hi hit => e.shaSep i hi (h.scope e hit)

theorem randomPublic {v : RAMMachine} (h : Draw p base s t) (g : Draw p base u v)
    (pub : Public p s u) : Quic.Random.RISCV64.Public t v := by
  unfold Quic.Random.RISCV64.Public
  rw [h.sp,g.sp,h.node,g.node,h.link,g.link,h.dst,g.dst,h.size,g.size,pub.2.1,pub.2.2.1]
  simp [stack,pub.1]

#print axioms randomEntry
end Quic.SendVN.RISCV64
