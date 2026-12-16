import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86ElicitingBit
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}

open Quic.HeapFree.X86_64 (cmp comparison_zero comparison_carry)

def updateLatestTrace (p : Buffers) (sent old : Address) : List Event :=
  [⟨addr p.entry 456,5,[(.read,frame p+24,8)]⟩,⟨addr p.entry 461,2,[]⟩] ++
    if sent.toNat ≤ old.toNat then [] else [⟨addr p.entry 463,5,[(.write,frame p+24,8)]⟩]

theorem updateLatest_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Visiting a s i item 456)
    (bits : s.regs.rcx = flagsW a.input item) (time : s.regs.r8 = packetTimeW a.input item)
    (result : latestLossW a.input.x (i+1) = wordMaximum (packetTimeW a.input item) (latestLossW a.input.x i)) :
    ∃ t, Steps (buffers a).entry (updateLatestTrace (buffers a) (packetTimeW a.input item) (latestLossW a.input.x i)) s t ∧
      Tracking a t i item 468 (prefixCursor a.input.x i) ∧
      t.regs.rcx = flagsW a.input item ∧ t.regs.r8 = packetTimeW a.input item := by
  let p := buffers a
  let u : Cpu := {cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rsp+24)) with rip := addr p.entry 461}
  let v : Cpu := {u with rip := addr p.entry (if u.flags.cf || u.flags.zf then 468 else 463)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 456 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 456 ≠ 708) h))
      (scalarStep (s := u) 461 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 461 ≠ 708) h)) (.stop v))
  have old : s.mem.readSize .q (s.regs.rsp+24) = latestLossW a.input.x i := by rw [h.sp];exact h.latest
  have flag : (u.flags.cf || u.flags.zf) = true ↔ (packetTimeW a.input item).toNat ≤ (latestLossW a.input.x i).toNat := by
    change ((cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rsp+24))).flags.cf ||
      (cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rsp+24))).flags.zf) = true ↔ _
    rw [comparison_zero,comparison_carry,time,old]
    have same (x y : Address) : x = y ↔ x.toNat = y.toNat :=
      ⟨fun h => congrArg BitVec.toNat h,BitVec.eq_of_toNat_eq⟩
    simp only [Bool.or_eq_true,decide_eq_true_eq,same];omega
  unfold updateLatestTrace
  by_cases earlier : (packetTimeW a.input item).toNat ≤ (latestLossW a.input.x i).toNat
  · rw [if_pos earlier,List.append_nil]
    have eq := result.trans (if_neg (Nat.not_lt.mpr earlier))
    have pcv : v.rip = addr p.entry 468 := congrArg (addr p.entry) (if_pos (flag.mpr earlier))
    refine ⟨v,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pcv,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    by rw [eq];exact h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    h.record⟩,bits,time⟩
    simpa only [observe,h.sp] using path
  rw [if_neg earlier]
  have pcv : v.rip = addr p.entry 463 := congrArg (addr p.entry) (if_neg (mt flag.mp earlier))
  let t : Cpu := {v with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.r8,rip := addr p.entry 468}
  have store :=
    scalarStep (s := v) 463 (by decide) image pcv h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 463 ≠ 708) h)) (.stop t)
  let val := latestLossW a.input.x (i+1)
  have eq : val = packetTimeW a.input item := result.trans (if_pos (Nat.lt_of_not_ge earlier))
  have mem : t.mem = s.mem.writeSize .q (slot p 24) val := by
    change s.mem.writeSize .q (s.regs.rsp+24) s.regs.r8 = _
    rw [h.sp,time,eq];rfl
  have stack := scratch_frame e.geometry s.mem 24 (by decide) val
  have saved := h.saved.stackPut e.geometry 24 (by decide) val
  have idx := scratch_written e.geometry s.mem 24 (by decide) val
  rw [← mem] at stack saved idx
  have view : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have keep (j : Nat) (fit : j+8 ≤ 120) (apart : 24+8 ≤ j ∨ j+8 ≤ 24) :
      t.mem.readSize .q (slot p j) = s.mem.readSize .q (slot p j) := by
    rw [mem];exact scratch_keep e.geometry _ 24 j (by decide) fit apart val
  have ct : Control a t := ⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  refine ⟨t,?_,⟨ct,rfl,h.atSlot,h.progress.reframe view,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    (keep 16 (by decide) (by decide)).trans h.number,
    h.delay,
    (keep 0 (by decide) (by decide)).trans h.cutoff,
    idx,
    (keep 8 (by decide) (by decide)).trans h.cursor,
    (keep 80 (by decide) (by decide)).trans h.first,
    (keep 88 (by decide) (by decide)).trans h.last,
    (keep 96 (by decide) (by decide)).trans h.span,
    (keep 64 (by decide) (by decide)).trans h.history,
    (keep 72 (by decide) (by decide)).trans h.remaining,
    h.record⟩,bits,time⟩
  simpa only [observe,h.sp,show v.regs.rsp = frame p from h.sp,List.cons_append,List.nil_append] using path.append store

end Quic.DetectLoss.Machine.X86_64
