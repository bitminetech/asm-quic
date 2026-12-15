import Proofs.QuicStreamDropBridge
import Proofs.QuicStreamDropX86Prepare

namespace Quic.StreamDrop.X86_64

open X86 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (Bytes Write Heap readLE)
open Quic.HeapFree (allocatedBlock)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load direct_target_after_slide)

structure Behavior {os : OS} (a : Invocation os) (r : Cpu) (es : List Event) : Prop where
  loop : ∃ tail effects final, es = prologueTrace (buffers a) ++ tail ∧
    LoopResult a.input.heap a.input.offsets (prologue (buffers a).entry a.initial) r tail effects final
  checked : Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry es a.initial r
  scope : ∀ e ∈ es, eventAllowed os.profile (buffers a) e
  bound : es.length ≤ 32 + 2424 * a.input.offsets.length

theorem witness {os : OS} {l : Load os.profile} {a : Invocation os} (entry : Loaded l a) :
    ∃ es r, Behavior a r es := by
  let p := buffers a
  have geo : Geometry os.profile p := entry.geometry
  obtain ⟨prefixRun, atLoop, ctl⟩ := Control.prologue entry
  have mem := (prologue_run entry).2.2.2.2.2.2.1
  have view : ∀ i < a.extent, stateBytes (bytes (prologue (buffers a).entry a.initial).mem) p i =
      stateBytes (bytes a.initial.mem) p i :=
    mem.state geo.stateValid (fun v state stack =>
      geo.stateApart (p.stackRead os.profile) (by simp) v state (write_is_readable_stack os p v stack))
  obtain ⟨r, tail, effects, final, result⟩ :=
    execute_loop entry ctl atLoop a.input.heap a.input.stream a.input.chain view
  have sites : Sites p (prologueTrace p) [0, 4, 7, 10, 14] := rfl
  have start := Checked.noCalls prefixRun (sites_away geo sites (by decide)) result.run.head
  refine ⟨_, r, ⟨⟨tail, effects, final, rfl, result⟩, start.append result.run, ?_, ?_⟩⟩
  · intro e mem
    exact (List.mem_append.mp mem).elim (prologue_scope geo e) (result.allowedEvents e)
  · rw [List.length_append]
    change 5 + tail.length ≤ _
    have bound := result.bound
    omega

theorem buffer_return {os : OS} {l : Load os.profile} {a : Invocation os} (entry : Loaded l a) :
    (buffers a).ret = continuation l := entry.returning

theorem buffer_entry {os : OS} {l : Load os.profile} {a : Invocation os} (entry : Loaded l a) :
    (buffers a).entry = l.actualEntry := by
  change a.caller.actualEntry = _
  rw [entry.caller]

end Quic.StreamDrop.X86_64
