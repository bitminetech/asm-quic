import Proofs.QuicStreamDropBitEight
import Proofs.QuicStreamDropRISCV64Clear

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}




def flagTrace (p : Buffers) (stream : Nat) : List Event :=
  [event p 56 [(.read, ptr p (flagsField stream), 8)],event p 60,event p 64]

theorem checkDone (entry : Loaded l a) (ctl : Control a s)
    (pc : At (a := a) l s 56)
    (pointer : HasWord s 5 (ptr (buffers a) (streamOf a))) :
    let p := buffers a
    let stream := streamOf a
    let done := receiveDone (stateBytes (bytes a s) p) stream
    ∃ t, Steps l.actualEntry a.callee.actualEntry (flagTrace p stream) s t ∧
      At (a := a) l t (if done then 68 else 82) ∧
      Control a t ∧ bytes a t = bytes a s ∧ HasWord t 5 (ptr (buffers a) (streamOf a)) := by
  let p := buffers a
  let stream := streamOf a
  let v := p.state + BitVec.ofNat 64 (flagsField stream)
  let flags := BitVec.ofNat 64 (readLE (stateBytes (bytes a s) p) (flagsField stream) 8)
  have g := entry.geometry
  have fit : flagsField stream + 8 ≤ p.extent := by
    have high : a.input.heap.start ≤ a.extent :=
      Nat.le_trans (Nat.le_add_right _ _) a.input.heap.containsHeap.2
    have bound : stream + 352 ≤ a.input.heap.start := a.input.stream.beforeHeap
    change stream + 48 + 8 ≤ a.extent
    omega
  have plus : ptr p stream + 48 = v := by
    simp only [v,flagsField,BitVec.ofNat_add,BitVec.add_assoc,stream,p,ptr]
    rfl
  let e := entry
  let m := bytes a s
  have mStart : bytes a s = m := rfl
  let off := flags
  have head : wordAt m v = off := stateWord g _ fit
  have align : flagsField stream % 8 = 0 := by
    have al : stream % 8 = 0 := a.input.stream.aligned
    unfold flagsField; omega
  obtain ⟨s16,run16,pc16,m16,w16_2,w16_5,w16_6⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 56 [(.read,v,8)]] s u ∧
        At (a := a) l u 60 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 5 (ptr p (streamOf a)) ∧
        HasWord u 6 (off) := by
    have step := one_load8 (src := 5) (dst := 6) e pc (by decide) (by decide) (by decide) (ptr p (streamOf a)) pointer 48 (by rfl)
      (v) (by exact plus) (stateScope e.geometry fit align).1
    have obs : observe (address l.actualEntry 56) 56 s = event p 56 [(.read,v,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s.regs.get? .x5 = some (ptr p (streamOf a)) := pointer
      simp only [observe,reg,word,Option.getD_some]
      rw [plus]
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 56 s 6 (mappedBytes (mapping a s) (v) 8)) (t := s) rfl).trans mStart
    have fresh := word_set (s := s) (n := 6) (base := l.actualEntry) (off := 56) (by decide) (mappedBytes (mapping a s) (v) 8)
    have eq : mappedBytes (mapping a s) (v) 8 = off := by
      rw [mappedWord (show (v).toNat+8 ≤ 2^64 from (stateFit e.geometry fit).2.2) mStart]
      exact head
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps ctl.sp (by decide) (by decide) (by decide),
      regStep_keeps pointer (by decide) (by decide) (by decide),
      result⟩

  let masked := off &&& 256
  obtain ⟨s60,run60,pc60,m60,w60_2,w60_5,w60_6⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 60] s16 u ∧
        At (a := a) l u 64 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧ HasWord u 5 (ptr p (streamOf a)) ∧ HasWord u 6 masked := by
    have step := one_reg (n := 6) e pc16 (by decide) (by decide) masked (by
      have rd := stage_reads l.actualEntry 60 6 off (by decide) w16_6
      change (execute_ITYPE 256 (r 6) (r 6) .ANDI).run _ = _
      change (rX_bits (r 6)).run (stage l.actualEntry 60 s16) = .ok off _ at rd
      simp only [execute_ITYPE, run_bind, rd, run_pure]
      erw [Quic.HeapFree.RISCV64.xregWrite _ 6 (by decide) _]
      rfl)
    have obs : observe (address l.actualEntry 60) 60 s16 = event p 60 := by
      unfold event; rw [show p.entry = _ from buffer_entry e]; rfl
    rw [obs] at step
    exact ⟨_,step.1,step.2,(bytes_mem_congr (a := a) (s := regStep l.actualEntry 60 s16 6 masked)
      (t := s16) rfl).trans m16,regStep_keeps w16_2 (by decide) (by decide) (by decide),
      regStep_keeps w16_5 (by decide) (by decide) (by decide),word_set (n := 6) (by decide) masked⟩
  have step := one_branch (lhs := 6) (rhs := 0) (target := 82) e pc60 (by decide)
    .eq 18 masked 0 (by decide) (by decide) w60_6 (by rfl) (by rfl)
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have obs : observe (address l.actualEntry 64) 64 s60 = event p 64 := by
    unfold event; rw [show p.entry = _ from buffer_entry e]; rfl
  have finish {u : RAMMachine} (pcu : At (a := a) l u (if masked = 0 then 82 else 68))
      (spu : HasWord u 2 (frame p)) (mem : bytes a u = m) : Control a u :=
    ⟨pcu.frame,spu,by rw [mem]; exact ctl.memory,by rw [mem]; exact ctl.saved⟩
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,obs] at step
  change ∃ t, Steps l.actualEntry a.callee.actualEntry (flagTrace p (streamOf a)) s t ∧
    At (a := a) l t (if flags.getLsbD 8 then 68 else 82) ∧ Control a t ∧ bytes a t = m ∧
    HasWord t 5 (ptr p (streamOf a))
  have eq : (if flags.getLsbD 8 then 68 else 82 : Nat) = (if masked = 0 then 82 else 68) := by
    unfold masked off
    simp only [bitEight]
    cases flags.getLsbD 8 <;> rfl
  rw [eq]
  by_cases z : masked = 0
  · rw [if_pos z,if_pos z] at step
    have pc' : At (a := a) l (jumpStep l.actualEntry 64 s60 (address l.actualEntry 82))
        (if masked = 0 then 82 else 68) := by rw [if_pos z]; exact step.2
    have last := (bytes_mem_congr (a := a) (s := jumpStep l.actualEntry 64 s60 (address l.actualEntry 82)) (t := s60) rfl).trans m60
    exact ⟨_,steps_append run16 (steps_append run60 step.1),pc',
      finish pc' (jump_keeps w60_2 (by decide) (by decide)) last,last,
      jump_keeps w60_5 (by decide) (by decide)⟩
  · rw [if_neg z,if_neg z] at step
    have pc' : At (a := a) l (skipStep l.actualEntry 64 s60)
        (if masked = 0 then 82 else 68) := by rw [if_neg z]; exact step.2
    have last := (bytes_mem_congr (a := a) (s := skipStep l.actualEntry 64 s60) (t := s60) rfl).trans m60
    exact ⟨_,steps_append run16 (steps_append run60 step.1),pc',
      finish pc' (skip_keeps w60_2 (by decide) (by decide)) last,last,
      skip_keeps w60_5 (by decide) (by decide)⟩

end Quic.StreamDrop.RISCV64
