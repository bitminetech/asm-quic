import Proofs.QuicHandshakeCompleteRISCV64Stage
import Proofs.QuicHandshakeCompleteRISCV64DiscardEffect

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

structure Prepared (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s 74
  base : HasWord s 10 (buffers a).state
  firstWord : getLocal (buffers a) (bytes a s) 0 = conn a
  scratch : Scratch s
  view : View (buffers a) (arena a s) (activate (arena a a.initial) (index a))

structure Submitted (a : Invocation) (s : RAMMachine) : Prop extends DiscardArgs a s where
  firstWord : getLocal (buffers a) (bytes a s) 0 = conn a
  secondWord : getLocal (buffers a) (bytes a s) 8 = 1
  view : View (buffers a) (arena a s) (activate (arena a a.initial) (index a))

theorem launch_bytes (a : Invocation) (s : RAMMachine) :
    bytes a (launch (buffers a) .discard s) = bytes a s := by
  apply bytes_mem_congr; rfl

def submitOps (a : Invocation) : List Event :=
  let p := buffers a
  [event p 74, event p 76 [(.write,localWord p 8,8)], event p 78]

def submitTrace (a : Invocation) := submitOps a ++ [callEvent (buffers a) .discard]

theorem submit_run (e : Loaded l a) (h : Prepared a s) :
    ∃ t, Steps (buffers a).entry (submitTrace a) s t ∧ Submitted a t := by
  let p := buffers a
  have entry : p.entry = l.actualEntry := buffer_entry e
  have pc0 : At (a := a) l s 74 := ⟨by rw [← entry]; exact h.pc,h.fixed.1⟩
  have r1 := one_addi (src := 0) (dst := 6) e pc0 (by decide) (by decide) (by decide) 0 rfl 1 rfl
  let s1 := regStep l.actualEntry 74 s 6 (1)
  have pc1 : At (a := a) l s1 76 := r1.2
  have w1_2 : HasWord s1 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have w1_10 : HasWord s1 10 (p.state) := regStep_keeps h.base (by decide) (by decide) (by decide)
  have w1_25 : HasWord s1 25 (reg a.initial .x25) := regStep_keeps h.fixed.2.1 (by decide) (by decide) (by decide)
  have w1_26 : HasWord s1 26 (reg a.initial .x26) := regStep_keeps h.fixed.2.2.1 (by decide) (by decide) (by decide)
  have w1_27 : HasWord s1 27 (reg a.initial .x27) := regStep_keeps h.fixed.2.2.2 (by decide) (by decide) (by decide)
  have w1_6 : HasWord s1 6 (1) := word_set (by decide) _
  have scope := (stackScope e 120 (by decide) (by decide)).2
  have ob2 : observe (address l.actualEntry 76) 76 s1 = event p 76 [(.write,localWord p 8,8)] := by
    have val : s1.regs.get? .x2 = some (frame p) := w1_2
    unfold event
    rw [entry]
    simp [observe,reg,val,localWord,slot]
  have r2 := one_store8 (base := 2) (src := 6) e pc1 (by decide) (by decide) (by decide)
    (frame p) 1 (localWord p 8) w1_2 w1_6 120 rfl rfl scope scope.2.1
  let s2 := storeStep l.actualEntry 76 s1 (a.physical (localWord p 8)) 8 ((1 : Address).setWidth (8*8))
  have pc2 : At (a := a) l s2 78 := r2.2
  rw [ob2] at r2
  have w2_2 : HasWord s2 2 (frame p) := store_keeps w1_2 (by decide) (by decide)
  have w2_10 : HasWord s2 10 (p.state) := store_keeps w1_10 (by decide) (by decide)
  have w2_25 : HasWord s2 25 (reg a.initial .x25) := store_keeps w1_25 (by decide) (by decide)
  have w2_26 : HasWord s2 26 (reg a.initial .x26) := store_keeps w1_26 (by decide) (by decide)
  have w2_27 : HasWord s2 27 (reg a.initial .x27) := store_keeps w1_27 (by decide) (by decide)
  have r3 := one_addi (src := 2) (dst := 11) e pc2 (by decide) (by decide) (by decide) (frame p) w2_2 112 rfl
  let s3 := regStep l.actualEntry 78 s2 11 (localWord p 0)
  have pc3 : At (a := a) l s3 80 := r3.2
  have w3_2 : HasWord s3 2 (frame p) := regStep_keeps w2_2 (by decide) (by decide) (by decide)
  have w3_10 : HasWord s3 10 (p.state) := regStep_keeps w2_10 (by decide) (by decide) (by decide)
  have w3_25 : HasWord s3 25 (reg a.initial .x25) := regStep_keeps w2_25 (by decide) (by decide) (by decide)
  have w3_26 : HasWord s3 26 (reg a.initial .x26) := regStep_keeps w2_26 (by decide) (by decide) (by decide)
  have w3_27 : HasWord s3 27 (reg a.initial .x27) := regStep_keeps w2_27 (by decide) (by decide) (by decide)
  have w3_11 : HasWord s3 11 (localWord p 0) := word_set (by decide) _
  have path := ((r1.1.append r2.1).append r3.1)
  have route : Steps p.entry (submitOps a) s s3 := by
    unfold submitOps event
    dsimp only
    unfold event at path
    rw [entry] at path
    simp only [entry, buffer_entry e]
    exact path
  have hit : AtSite a s3 80 := by unfold AtSite; rw [buffer_entry e];exact pc3.pc
  have mem : bytes a s3 = putLocal p (bytes a s) 8 1 :=
    storeBytes (s := s1) e (stackFit e.geometry (d := 120) (by decide)).2.2 scope 76 1 rfl
  have fix : Fixed a s3 := ⟨pc3.frame,w3_25,w3_26,w3_27⟩
  obtain ⟨ctrl,v,second⟩ := Control.localStore e h.toControl h.view 8 (by decide) 1 mem w3_2 fix
  have first : getLocal p (bytes a s3) 0 = conn a := by
    rw [mem,local_keep e.geometry _ 8 0 (by decide) (by decide) (by decide)]
    exact h.firstWord
  obtain ⟨go,arrived,view⟩ := launch_site e ctrl .discard hit h.scratch.regStep.storeStep.regStep
  have same : bytes a (launch p .discard s3) = bytes a s3 := launch_bytes a s3
  have lo : getLocal p (bytes a (launch p .discard s3)) 0 = conn a := by rw [same];exact first
  have hi : getLocal p (bytes a (launch p .discard s3)) 8 = 1 := by rw [same];exact second
  refine ⟨launch p .discard s3,route.append go,⟨arrived,?_,?_⟩,lo,hi,View.trans view v⟩
  · exact launch_word p .discard w3_10 (by decide) (by decide) (by decide)
  · exact launch_word p .discard w3_11 (by decide) (by decide) (by decide)

end Quic.HandshakeComplete.Machine.RISCV64
