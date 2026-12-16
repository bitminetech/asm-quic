import Proofs.QuicDiscardSpaceRISCV64Clear
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



structure TimerStart (a : Invocation) (s : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some (childEntry (buffers a) .timer)
  sp : HasWord s 2 (frame (buffers a))
  link : HasWord s 1 (linkPC (buffers a) .timer)
  fixed : Fixed a s
  saved : Spills (buffers a) a.initial (bytes a s)
  writes : MemoryFrame (mutable .linuxRV (buffers a)) (bytes a a.initial) (bytes a s)
  timerRegs : TimerRegs s
  oldConn : HasWord s 9 (connection a)
  oldSpace : HasWord s 19 (pn a)
  conn : HasWord s 10 (connection a)
  now : HasWord s 11 ((buffers a).state + 208)

def timerSetup (p : Buffers) : List Event := [event p 146, event p 148, callEvent p .timer]

theorem start_timer (e : Loaded l a)
    {m : Bytes} (h : ResetAt a s 146 m) :
    ∃ t, Steps (buffers a).entry (timerSetup (buffers a)) s t ∧
      TimerStart a t ∧ View (buffers a) (arena a t) m := by
  let p := buffers a
  have base := buffer_entry e
  have pc : At (a := a) l s 146 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have mv := move_reg (src := 9) (dst := 10) e pc (by decide) (by decide) (by decide)
    (connection a) h.connPtr rfl
  let u := regStep l.actualEntry 146 s 10 (connection a)
  have cu : At (a := a) l u 148 := mv.2
  have arg := one_addi (src := 25) (dst := 11) e cu (by decide) (by decide) (by decide)
    p.state (regStep_keeps (h.base) (by decide) (by decide) (by decide)) 208 rfl
  let t := regStep l.actualEntry 148 u 11 (p.state + 208)
  have ct : At (a := a) l t 152 := arg.2
  have atCall : AtSite a t (callOffset .timer) := by unfold AtSite;rw [base];exact ct.pc
  obtain ⟨call,ip,fixed⟩ := launch_run e ct.frame .timer atCall (dest_aligned e .timer)
  have run : Steps p.entry [event p 146,event p 148] s t := by
    unfold event
    rw [show p.entry = l.actualEntry from base]
    exact mv.1.append arg.1
  have stable : bytes a (launch p .timer t) = bytes a s :=
    bytes_mem_congr (a := a) (s := launch p .timer t) (t := s) rfl
  have saved := h.saved
  have wr := h.writes
  rw [← stable] at saved wr
  have r : TimerRegs u := h.timerRegs.set (by decide) (by decide)
  have rt : TimerRegs t := r.set (by decide) (by decide)
  refine ⟨launch p .timer t,run.append call,⟨ip,?_,launch_link p .timer t,fixed,saved,wr,
    rt.launched p .timer,?_,?_,?_,?_⟩,?_⟩
  · exact launch_word p .timer (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .timer (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .timer (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · have conn : HasWord u 10 (connection a) := word_set (by decide) _
    exact launch_word p .timer (regStep_keeps (conn) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .timer (word_set (by decide) _) (by decide) (by decide) (by decide)
  · unfold arena
    rw [stable]
    exact h.view

end Quic.DiscardSpace.Machine.RISCV64
