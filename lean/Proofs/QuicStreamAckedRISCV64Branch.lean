import Proofs.QuicStreamAckedRISCV64MarkResult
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


def Located (a : Invocation) (s : RAMMachine) (i : Nat) :=
  s.regs.get? .PC = some (address (buffers a).entry i)

structure Working (a : Invocation) (s : RAMMachine) (r : Interval) : Prop extends Control a s where
  state : HasWord s 9 (buffers a).state
  ptr : HasWord s 8 (streamPtr a)
  start : HasWord s 19 r.start
  stop : HasWord s 20 r.stop

structure Branch (a : Invocation) (s : RAMMachine) : Prop extends Working a s (input a).incoming where
  pc : Located a s (if (input a).fin = 0 then 76 else 60)
  view : View (buffers a) (arena a s) (arena a a.initial)
  flag : HasWord s 12 (flags a)
  scratch : Scratch s

theorem Tested.view (h : Tested a s) (g : Geometry .linuxRV (buffers a)) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  h.stackOnly.state g

def branchTrace (p : Buffers) : List Event := [event p 58]

theorem branch_run (e : Loaded l a) (h : Tested a s) (live : skipped a = false) :
    ∃ t, Steps (buffers a).entry (branchTrace (buffers a)) s t ∧ Branch a t := by
  have pc : At (a := a) l s 58 := by
    refine ⟨?_,h.fixed⟩
    rw [← buffer_entry e]
    simpa only [live,Bool.false_eq_true,if_false] using h.pc
  have step := one_branch (lhs := 13) (rhs := 0) (target := 76) e pc (by decide)
    .eq 18 _ 0 (by decide) (by decide) h.fin rfl rfl (pc_relative _ _ rfl) (by decide)
  have obs : observe (address l.actualEntry 58) 58 s = event (buffers a) 58 := by
    unfold event; rw [buffer_entry e]; rfl
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at step
  rw [obs,← buffer_entry e] at step
  by_cases fin : (input a).fin = 0 <;> simp only [fin, decide_true,decide_false,
    Bool.false_eq_true,if_false,if_true,not_true_eq_false] at step
  · obtain ⟨path,next⟩ := step
    refine ⟨_,path,⟨⟨jump_keeps h.sp (by decide) (by decide),next.frame,h.saved,h.writes⟩,
      jump_keeps h.state (by decide) (by decide),
      jump_keeps h.ptr (by decide) (by decide),
      jump_keeps h.start (by decide) (by decide),
      jump_keeps h.stop (by decide) (by decide)⟩,
      ?_,h.view e.geometry,jump_keeps h.flag (by decide) (by decide),h.scratch.jumpStep⟩
    unfold Located
    simp only [fin,if_true,if_false]
    have eq := next.pc
    rw [← buffer_entry e] at eq
    exact eq
  · obtain ⟨path,next⟩ := step
    refine ⟨_,path,⟨⟨skip_keeps h.sp (by decide) (by decide),next.frame,h.saved,h.writes⟩,
      skip_keeps h.state (by decide) (by decide),
      skip_keeps h.ptr (by decide) (by decide),
      skip_keeps h.start (by decide) (by decide),
      skip_keeps h.stop (by decide) (by decide)⟩,
      ?_,h.view e.geometry,skip_keeps h.flag (by decide) (by decide),h.scratch.skipStep⟩
    unfold Located
    simp only [fin,if_true,if_false]
    have eq := next.pc
    rw [← buffer_entry e] at eq
    exact eq

end Quic.StreamAcked.RISCV64
