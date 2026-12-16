import Proofs.QuicDetectLossRISCV64AckCheck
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def successTrace (p : Buffers) := [event p 480,event p 482] ++ returnTrace p

theorem success_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (h : Control a s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 480)) :
    ∃ t, Steps (buffers a).entry (successTrace (buffers a)) s t ∧ Returned a t ∧
      bytes a t = bytes a s := by
  let p := buffers a
  have whereAt : At (a := a) l s 480 := ⟨by rw [← buffer_entry e];exact pc,h.fixed⟩
  have li := one_addi (src := 0) (dst := 10) e whereAt (by decide) (by decide) (by decide) 0 rfl 0 rfl
  let u := regStep l.actualEntry 480 s 10 0
  have cu : At (a := a) l u 482 := li.2
  have jump := one_jal (dest := 486) e cu (by decide) 4 rfl (pc_relative _ _ rfl) (by decide)
  let v := jumpStep l.actualEntry 482 u (address l.actualEntry 486)
  have path : Steps p.entry [event p 480,event p 482] s v := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    exact li.1.append jump.1
  have sp : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have cv : Control a v := ⟨jump_keeps sp (by decide) (by decide),jump.2.frame,h.saved,h.writes⟩
  have val : HasWord u 10 0 := word_set (by decide) _
  obtain ⟨t,ret,done,same⟩ := return_run e cv (by rw [buffer_entry e];exact jump.2.pc)
    (by rw [status,if_pos valid];exact jump_keeps val (by decide) (by decide))
  exact ⟨t,path.append ret,done,same⟩

def beforeSpace (p : Buffers) := startTrace p ++ (spaceSetup p ++ [callEvent p .space])
def afterSpace (a : Invocation) :=
  let p := buffers a
  clearTrace p (spacePtr a) ++ (readTrace p (spacePtr a) ++ checkTrace p)

theorem through_ack (e : Loaded l a) (present : Scratch a.initial)
    (valid : a.input.x.space ≤ 2) {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun a (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (afterSpace a) v t ∧
      AckState a t (if a.input.x.largestAcked = none then 480 else 78) := by
  obtain ⟨s,beginning,h⟩ := start e present
  rw [if_neg (Nat.not_lt.mpr valid)] at h
  obtain ⟨u,call,entered⟩ := space_start e valid h
  obtain ⟨es,v,run⟩ := entered.total e z
  obtain ⟨ev,events,_,_⟩ := run.evidence e entered
  subst es
  obtain ⟨m,reset,done⟩ := clear_run e (ev.found e entered)
  obtain ⟨w,rd,state⟩ := ack_read e done
  obtain ⟨t,test,checked⟩ := ack_check e valid state
  exact ⟨u,v,t,beginning.append call,entered,run,reset.append (rd.append test),checked⟩

theorem no_ack_run (e : Loaded l a) (present : Scratch a.initial)
    (valid : a.input.x.space ≤ 2) (noAck : a.input.x.largestAcked = none)
    {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun a (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (afterSpace a ++ successTrace (buffers a)) v t ∧ Returned a t ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  obtain ⟨u,v,w,first,entered,child,rest,h⟩ := through_ack e present valid z
  rw [if_pos noAck] at h
  obtain ⟨t,ret,done,same⟩ := success_run e valid h.toControl h.pc
  refine ⟨u,v,t,first,entered,child,rest.append ret,done,cleared_post a.input valid noAck ?_⟩
  unfold arena
  rw [same]
  exact h.view

end Quic.DetectLoss.Machine.RISCV64
