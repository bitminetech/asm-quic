import Proofs.QuicStreamAckedRISCV64Public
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
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {z : Deployment l a}

theorem reset_complete (h : Ready l a z) (off : skipped a = true)
    (first : Steps (buffers a).entry (openTrace (buffers a) (input a).stream) a.initial s)
    (test : Tested a s) : ∃ log t, Completed a z log t := by
  have e := h.loaded
  obtain ⟨t,run,abi,view⟩ := reset_run e test off
  let p := buffers a
  let xs := skipLog p (input a)
  have prefixRun : Route a z.children xs a.initial t :=
    .append (.straight first (open_safe e.geometry (slot_fit a))) (.straight run (return_safe e))
  refine ⟨⟨xs,[],[],[],[]⟩,t,.skipped prefixRun,abi,a.input.skipped off view,?_,?_⟩
  · rw [Visible,skip_public,if_pos off];rfl
  · have bound : xs.length ≤ 96 := skip_bound p (input a)
    change xs.length + 0 + 0 + 0 + 0 ≤ _
    omega

private theorem restage {pair : Bytes × Option Interval} {v : Option Interval}
    (h : Staged a s pair) (choice : pair.2 = v) : Staged a s (pair.1,v) := by
  cases pair
  rw [← choice]
  exact h

theorem lead_run (h : Ready l a z) (live : skipped a = false)
    (first : Steps (buffers a).entry (openTrace (buffers a) (input a).stream) a.initial s)
    (test : Tested a s) {v : Option Interval}
    (choice : (phase (bytes a a.initial) (buffers a)).2 = v) :
    ∃ t, Route a z.children (leadLog (publicKey a.input) v.isSome) a.initial t ∧
      Moving a v.isSome t (v.getD (input a).incoming) ∧
      View (buffers a) (arena a t) (phase (bytes a a.initial) (buffers a)).1 := by
  have e := h.loaded
  obtain ⟨u,fin,marked⟩ := fin_run e test live
  obtain ⟨w,attempt,staged⟩ := stage_run e h.insert marked rfl rfl rfl
  unfold phase at choice ⊢
  simp only [arena,input] at staged ⊢
  have prepared := restage staged choice
  obtain ⟨t,call,args,view⟩ := move_run e z.children prepared
  have path : Route a z.children _ a.initial s :=
    .straight first (open_safe e.geometry (slot_fit a))
  have next : Route a z.children _ s u := .straight fin (finSafe e.geometry (slot_fit a))
  refine ⟨t,?_,args,view⟩
  simp only [leadLog,publicKey,buffers]
  simpa only [arena,input,buffers] using path.append (next.append (attempt.append call))

end Quic.StreamAcked.RISCV64
