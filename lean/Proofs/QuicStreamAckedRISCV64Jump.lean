import Proofs.QuicStreamAckedRISCV64LossBack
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

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data .linuxRV}

variable {call : StreamLoss.RVBody.Call} {es : List RetryEvent}

def skipAdvance (p : Buffers) : Event := event p 168

theorem skipAdvance_safe (g : Geometry .linuxRV p) : allowed .linuxRV p (skipAdvance p) :=
  siteBound g 168 (ops := []) (by decide) (by simp)

theorem jump_end (e : Loaded l a) (h : Control a s)
    (pc : Located a s (resumeOffset .retry)) :
    ∃ t, Steps (buffers a).entry [skipAdvance (buffers a)] s t ∧ Control a t ∧
      Located a t 178 ∧ bytes a t = bytes a s ∧ HeapFree.RISCV64.PresentAfter s t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have start : At (a := a) l s 168 := ⟨by rw [← base]; exact pc,h.fixed⟩
  obtain ⟨jump,after⟩ := one_jal (off := 168) (dest := 178) e start (by decide) 10 rfl
    (pc_relative _ _ rfl) (by decide)
  have op : observe (address l.actualEntry 168) 168 s = skipAdvance p := by
    unfold skipAdvance event;rw [base];rfl
  rw [op] at jump
  conv at jump => arg 1; rw [← base]
  refine ⟨_,jump,⟨jump_keeps h.sp (by decide) (by decide),after.frame,h.saved,h.writes⟩,?_,rfl,
    ((HeapFree.RISCV64.present_put _ _ _).trans (HeapFree.RISCV64.present_put _ _ _)).trans
      (HeapFree.RISCV64.present_put _ _ _)⟩
  unfold Located
  rw [buffer_entry e]
  exact after.pc

theorem retry_exit (e : Loaded l a) (h : Control a s) (temps : StreamAdvance.RISCV64.Scratch s)
    (pc : Located a s (resumeOffset .retry)) (d : Children l)
    (out : Registered.Outcome a.input (arena a s)) :
    let p := buffers a
    ∃ t, Route a d (localLog [skipAdvance p] ++ localLog (returnTrace p)) s t ∧
      Returned a t ∧ Registered.Outcome a.input (arena a t) := by
  obtain ⟨u,jump,c,loc,mem,keep⟩ := jump_end e h pc
  obtain ⟨t,steps,abi,last⟩ := return_run e c loc (fun r hr => keep r (temps r hr))
  refine ⟨t,Route.append (.straight jump ?_) (.straight steps (return_safe e)),abi,?_⟩
  · intro ev hv
    rw [List.mem_singleton] at hv
    subst ev
    exact skipAdvance_safe e.geometry
  · unfold arena
    rw [last,mem]
    exact out

end Quic.StreamAcked.RISCV64
