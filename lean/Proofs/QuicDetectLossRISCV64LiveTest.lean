import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64ReadInfo
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

theorem one_and {off lhs rhs dst : Nat} (e : Loaded l a)
    (h : At (a := a) l s off) (site : off ∈ rvSites)
    (lk : ReadableReg lhs) (rk : ReadableReg rhs) (wr : WritesReg dst)
    (x y : Address) (lval : HasWord s lhs x) (rval : HasWord s rhs y)
    (op : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) =
      .RTYPE (r (BitVec.ofNat 5 rhs),r (BitVec.ofNat 5 lhs),r (BitVec.ofNat 5 dst),.AND)) :
    let t := regStep l.actualEntry off s dst (x &&& y)
    Steps l.actualEntry [observe (address l.actualEntry off) off s] s t ∧
      At (a := a) l t (off + instructionWidth off) := by
  apply one_reg e h site wr
  unfold executeLeaf execute
  rw [op]
  simp only [execute_RTYPE,run_bind,stage_reads _ _ _ _ lk lval,
    stage_reads _ _ _ _ rk rval,run_pure]
  erw [xregWrite _ _ wr];rfl


def liveTestTrace (p : Buffers) := [event p 232,event p 236,event p 240]

theorem liveTest_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (h : Visiting a s i item 232) (info : HasWord s 5 (infoW a.input item)) :
    ∃ t, Steps (buffers a).entry (liveTestTrace (buffers a)) s t ∧
      Visiting a t i item (if item.live = none then 196 else 244) ∧ HasWord t 5 (infoW a.input item) := by
  let p := buffers a
  have dead := info_dead a.input valid h.atSlot
  have pc : At (a := a) l s 232 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have high := one_reg (n := 6) e pc (by decide) (by decide) 0x1000000 (by
    change (execute_UTYPE 0x1000 (r 6) .LUI).run _ = _
    simp only [execute_UTYPE,run_bind,run_pure]
    erw [xregWrite _ 6 (by decide) _]
    rfl)
  let u := regStep l.actualEntry 232 s 6 0x1000000
  have cu : At (a := a) l u 236 := high.2
  have mask := one_and (lhs := 5) (rhs := 6) (dst := 6) e cu (by decide)
    (by decide) (by decide) (by decide) (infoW a.input item) 0x1000000
    (regStep_keeps info (by decide) (by decide) (by decide)) (word_set (by decide) _) rfl
  let v := regStep l.actualEntry 236 u 6 (infoW a.input item &&& 0x1000000)
  have cv : At (a := a) l v 240 := mask.2
  have br := one_branch (lhs := 6) (rhs := 0) (target := 196) e cv (by decide)
    .eq (-44) (infoW a.input item &&& 0x1000000) 0 (by decide) (by decide)
    (word_set (by decide) _) rfl rfl (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  simp only [decide_eq_true_eq,beq_iff_eq,dead] at br
  unfold liveTestTrace event
  rw [buffer_entry e]
  by_cases unused : item.live = none
  · rw [if_pos unused,if_pos unused] at br
    rw [if_pos unused]
    exact ⟨_,high.1.append (mask.1.append br.1),
      ⟨⟨jump_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    jump_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.jumpStep,
    jump_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    jump_keeps (regStep_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      jump_keeps (regStep_keeps (regStep_keeps (info) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
  · rw [if_neg unused,if_neg unused] at br
    rw [if_neg unused]
    exact ⟨_,high.1.append (mask.1.append br.1),
      ⟨⟨skip_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    skip_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.skipStep,
    skip_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    skip_keeps (regStep_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      skip_keeps (regStep_keeps (regStep_keeps (info) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩

end Quic.DetectLoss.Machine.RISCV64
