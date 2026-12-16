import Proofs.QuicStreamAckedRISCV64Cmp
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

structure Checkpoint (a : Invocation) (s : RAMMachine) (r : Interval) (i : Nat) : Prop
    extends Working a s r where
  pc : Located a s i
  scratch : Scratch s
  packet : Packed (buffers a) (bytes a s) (input a).incoming 6

def decisionTrace (p : Buffers) : List Event :=
  [event p 94,event p 96]

theorem decisionSafe (g : Geometry .linuxRV p) :
    ∀ ev ∈ decisionTrace p, allowed .linuxRV p ev := by
  intro ev mem
  simp only [decisionTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 94 (by decide); simp
  · apply siteBound g 96 (by decide); simp

theorem decision_run (e : Loaded l a) {r : Interval} {v : Address}
    (h : Inserted a false s r v) :
    ∃ t, Steps (buffers a).entry (decisionTrace (buffers a)) s t ∧
      Checkpoint a t r (if v = 1 then 100 else 170) ∧
      arena a t = arena a s := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have start : At (a := a) l s 94 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 94 s 12 1
  have first : Steps l.actualEntry [event p 94] s u ∧ At (a := a) l u 96 := by
    have run := one_addi (src := 0) (dst := 12) e start (by decide) (by decide) (by decide)
      0 rfl 1 rfl
    have obs : observe (address l.actualEntry 94) 94 s = event p 94 := by
      unfold event; rw [base]; rfl
    rw [obs] at run
    exact run
  have step := one_branch (lhs := 10) (rhs := 12) (target := 170) e first.2 (by decide)
    .ne 74 v 1 (by decide) (by decide)
    (regStep_keeps h.code (by decide) (by decide) (by decide))
    (word_set (by decide) _) rfl (pc_relative _ _ rfl) (by decide)
  have obs : observe (address l.actualEntry 96) 96 u = event p 96 := by
    unfold event; rw [base];rfl
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at step
  rw [obs] at step
  by_cases eq : v = 1 <;> simp only [eq,ne_eq,not_true_eq_false,not_false_eq_true,
    decide_true,decide_false,Bool.false_eq_true,if_false,if_true] at step
  · obtain ⟨run,next⟩ := step
    have path := first.1.append run
    have path' := path
    rw [← base] at path' next
    refine ⟨_,path',⟨⟨⟨skip_keeps (regStep_keeps h.sp (by decide) (by decide) (by decide))
      (by decide) (by decide),next.frame,h.saved,h.writes⟩,
      skip_keeps (regStep_keeps h.state (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps h.ptr (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps h.start (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps h.stop (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      ?_,h.scratch.regStep.skipStep,h.packet⟩,rfl⟩
    have loc := next.pc
    rw [← base] at loc
    simp only [Located,eq,if_true,if_false]
    exact loc
  · obtain ⟨run,next⟩ := step
    have path := first.1.append run
    have path' := path
    rw [← base] at path' next
    refine ⟨_,path',⟨⟨⟨jump_keeps (regStep_keeps h.sp (by decide) (by decide) (by decide))
      (by decide) (by decide),next.frame,h.saved,h.writes⟩,
      jump_keeps (regStep_keeps h.state (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps h.ptr (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps h.start (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps h.stop (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      ?_,h.scratch.regStep.jumpStep,h.packet⟩,rfl⟩
    have loc := next.pc
    rw [← base] at loc
    simp only [Located,eq,if_true,if_false]
    exact loc

end Quic.StreamAcked.RISCV64
