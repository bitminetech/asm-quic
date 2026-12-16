import Proofs.QuicHandshakeCompleteRISCV64DiscardArgs
import Proofs.QuicDiscardSpaceRISCV64Memory
import Proofs.RISCV64Resident

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

private theorem targetAligned (base : Address) (off : Nat)
    (aligned : base.toNat % 4 = 0) (multiple : off % 4 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem DiscardArgs.parentFrame (h : DiscardArgs a s) (i : ActualInput a d s)
    (f : DiscardSpace.Machine.RISCV64.CallFrame (discardCall a d s i) t) : CallFrame a t :=
  ⟨fun r nr => (h.fixed.1.regs r nr).trans (f.regs r nr),
    fun j hj => (h.fixed.1.ram j hj).trans (f.ram j hj),h.fixed.1.retains.trans f.retains⟩

theorem DiscardArgs.registers (h : DiscardArgs a s) :
    ∀ r ∈ [.x2,.x8,.x9,.x10,.x11,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
      (s.regs.get? r).isSome := by
  have sp : s.regs.get? .x2 = some (frame (buffers a)) := h.sp
  have saved : s.regs.get? .x25 = some (reg a.initial .x25) := h.fixed.2.1
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact h.scratch _ (by decide) | simp only [sp,h.state,h.request,saved,Option.isSome_some]

theorem DiscardArgs.loaded (h : DiscardArgs a s) (e : Loaded l a)
    (z : DiscardCode a d) (i : ActualInput a d s) :
    DiscardSpace.Machine.RISCV64.Loaded (d.load .discard) (discardCall a d s i) := by
  have bd := bound_calls e d
  have g := e.geometry
  have b := g.borrow d
  have layout : DiscardSpace.Machine.RISCV64.buffers (discardCall a d s i) = (discardBuffers (buffers a) d) := h.layout e d
  have link : s.regs.get? .x1 = some (continuation (d.load .discard)) := by
    rw [continuation_eq bd];exact h.link
  have keep (v : Address) (hit : a.footprint (a.physical v).toNat) :
      mappedRead a.physical s v = mappedRead a.physical a.initial v := by
    unfold mappedRead
    rw [h.fixed.1.ram _ hit]
  have wr (v n) (w : DiscardSpace.Machine.RISCV64.canWrite (DiscardSpace.Machine.RISCV64.buffers (discardCall a d s i)) v n) :
      canWrite (buffers a) v n := by
    rw [layout] at w
    exact ⟨w.1,w.2.1,w.2.2.imp_right b.write_area⟩
  have rd (v n) (r : DiscardSpace.Machine.RISCV64.canRead (DiscardSpace.Machine.RISCV64.buffers (discardCall a d s i)) v n) :
      canRead (buffers a) v n := by
    rw [layout] at r
    exact ⟨r.1,r.2.1,r.2.2.imp_right fun hit => .inr (g.stack_read (b.read_area hit))⟩
  refine ⟨rfl,h.pc_eq e d,link,h.registers,?_,?_,?_,?_,?_,?_,?_,
    fun t f => e.live t (h.parentFrame i f),fun t f => e.translation t (h.parentFrame i f),
    fun t f => z.fetch t (h.parentFrame i f),fun v q n w => e.writeInjective v q n (wr v n w),
    fun v n w => e.writeLinear v n (wr v n w),fun v n w => e.writesApart v n (wr v n w),
    fun t f v n r => e.loads t (h.parentFrame i f) v n (rd v n r),
    fun t f v n w => e.stores t (h.parentFrame i f) v n (wr v n w)⟩
  · rw [layout]
    apply bd.discard_binding g
    intro j hj
    have orig : readsImage (mappedRead a.physical a.initial) (buffers a).entry (fetchImage .linuxRV) := by
      rw [buffer_entry e];exact e.wrapperCode
    refine Eq.trans (keep _ (e.codeProtected _ ?_)) (orig j hj)
    exact offset_in g.codeValid
      (show inside ((buffers a).code .linuxRV) (buffers a).entry (fetchImage .linuxRV).length from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) hj
  · rw [layout];exact bd.discard_geometry g e.stackAligned z.text
  · rw [layout];exact g.child_align e.stackAligned
  · rw [bd.dest,buffer_entry e]
    exact targetAligned _ _ e.codeAligned (by decide)
  · change Sail.BitVec.access (continuation (d.load .discard)) 0 = 0#1
    rw [bd.ret,buffer_entry e]
    exact address_aligned e (Site.discard.resume .linuxRV) (by decide)
  · intro j hj
    refine Eq.trans (keep _ (z.protectedCode _ ?_)) (z.child j hj)
    exact offset_in z.text.valid
      (show inside ((discardBuffers (buffers a) d).code .linuxRV) (d.load .discard).actualEntry
        (DiscardSpace.Registered.fetchImage .linuxRV).length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj
  · rw [layout];exact z.protectedCode

end Quic.HandshakeComplete.Machine.RISCV64
