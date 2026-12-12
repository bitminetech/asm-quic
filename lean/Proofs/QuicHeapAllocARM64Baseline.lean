import Proofs.QuicHeapAllocARM64Success
import Proofs.QuicHeapAllocARM64Failure
import Proofs.QuicHeapAllocARM64Interaction
import Proofs.QuicHeapAllocPublic
import Proofs.QuicPut24Contract

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline
open Quic.Put24.Contract (Load Profile)

attribute [local irreducible] readLE select requestedOrder

def canonicalTrace (data : Public) (choice : Option (Nat × Nat × Nat)) : List Event :=
  if data.heapSize < data.request + 16 then entryTrace data.pointers ++ emptyTail data.pointers
  else
    match choice with
    | none => exhaustedTrace data.pointers ((requestedOrder data.request).getD 6) data.heapSize.log2
    | some (want, k, offset) =>
      successTrace data.pointers data.heapStart want k offset (data.selectedNext.getD noBlock)

def referenceTrace (m : Bytes) (p : Buffers) : List Event :=
  canonicalTrace (publicKey m p)
    (select (stateBytes m p) (readLE (stateBytes m p) heapSizeField 8) (requestWord m p))

theorem public_trace {m m' : Bytes} {p p' : Buffers}
    (eq : publicKey m p = publicKey m' p') : referenceTrace m p = referenceTrace m' p' := by
  unfold referenceTrace
  rw [eq, selected_public eq]

structure CorrectReturn {profile : Profile} (load : Load profile) (a : Invocation)
    (events : List Event) (t : State) : Prop where
  run : Steps load.actualEntry events a.initial t
  pc : t.pc = returnPC load
  status : reg t 0 = 0
  memory : bytes t.mem = outputBytes (bytes a.initial.mem) (buffers load.actualEntry a)
  access : ∀ event ∈ events, permitted (buffers load.actualEntry a) image.length 0 event
  bound : events.length ≤ 1400
  live : t.status = a.initial.status
  sp : t.sp = a.initial.sp
  vectors : t.vregs = a.initial.vregs
  registers : ∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = a.initial.regs.read r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem realizes_reference {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) :
    ∃ t, CorrectReturn load a (referenceTrace (bytes a.initial.mem) (buffers load.actualEntry a)) t := by
  let p := buffers load.actualEntry a
  let m := stateBytes (bytes a.initial.mem) p
  let n := requestWord (bytes a.initial.mem) p
  obtain ⟨h⟩ := e.heap
  let data := publicKey (bytes a.initial.mem) p
  have size : data.heapSize = blockBytes h.top := h.size
  have request : data.request = n := rfl
  have base : data.pointers = p := rfl
  have start : data.heapStart = h.start := h.startWord
  let chosen := select m (readLE m heapSizeField 8) n
  change ∃ t, CorrectReturn load a (canonicalTrace data chosen) t
  have choiceTop : chosen = select m (blockBytes h.top) n := by
    unfold chosen
    have exactSize : readLE m heapSizeField 8 = blockBytes h.top := h.size
    rw [exactSize]
  by_cases large : blockBytes h.top < n + 16
  · have guard : data.heapSize < data.request + 16 := by rwa [size, request]
    have trace : canonicalTrace data chosen = entryTrace p ++ emptyTail p := by
      unfold canonicalTrace
      simp only [if_pos guard, base]
    rw [trace]
    obtain ⟨t, run, pc, status, memEq, scope, live, sp, vec, saved⟩ := oversize_reference e h large
    exact ⟨t, run, pc, status, memEq, scope, by simp [entryTrace, emptyTail], live, sp, vec, saved⟩
  · have fits := Nat.le_of_not_gt large
    have guard : ¬ data.heapSize < data.request + 16 := by rwa [size, request]
    cases pick : select m (blockBytes h.top) n with
    | none =>
      obtain ⟨want, wanted, t, run, pc, status, memEq, scope, bound, live, sp, vec, saved⟩ :=
        exhausted_reference e h fits pick
      have trace : canonicalTrace data chosen = exhaustedTrace p want h.top := by
        unfold canonicalTrace
        rw [if_neg guard, choiceTop, pick]
        change exhaustedTrace data.pointers ((requestedOrder data.request).getD 6) data.heapSize.log2 = _
        have wanted' : requestedOrder n = some want := wanted
        rw [base, size, request, wanted']
        simp only [Option.getD_some, blockBytes, Nat.log2_two_pow]
      rw [trace]
      exact ⟨t, run, pc, status, memEq, scope, bound, live, sp, vec, saved⟩
    | some found =>
      obtain ⟨want, k, offset⟩ := found
      have next : data.selectedNext = some (readLE m (h.start + offset + 8) 8) := by
        change chosen.map (fun (_, _, offset) => readLE m (readLE m heapOffsetField 8 + offset + 8) 8) = _
        rw [choiceTop, pick, Option.map_some, show readLE m heapOffsetField 8 = h.start from h.startWord]
      have trace : canonicalTrace data chosen =
          successTrace p h.start want k offset (readLE m (h.start + offset + 8) 8) := by
        unfold canonicalTrace
        rw [if_neg guard, choiceTop, pick]
        change successTrace data.pointers data.heapStart want k offset (data.selectedNext.getD noBlock) = _
        rw [base, start, next, Option.getD_some]
      rw [trace]
      obtain ⟨t, run, pc, status, memEq, scope, bound, live, sp, vec, saved⟩ :=
        success_execution e h want k offset pick
      exact ⟨t, run, pc, status, memEq, scope, bound, live, sp, vec, saved⟩

private theorem every_return {os : OS} {load : Load os.profile} {a : Invocation}
    {events : List Event} {t : State} (e : LoadedEntry load a)
    (run : (registered os).run load a events t) :
    events = referenceTrace (bytes a.initial.mem) (buffers load.actualEntry a) ∧
      CorrectReturn load a events t := by
  obtain ⟨u, ref⟩ := realizes_reference e
  obtain ⟨rfl, rfl⟩ := @first_return_unique load.actualEntry a.initial t u events _ run.1 ref.run (run.2.trans ref.pc.symm)
    (fun i ne => return_outside e i (run.2.symm.trans ne))
  exact ⟨rfl, ref⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  have statusProof : Executions (registered os) (fun _ _ _ t => reg t 0 = 0) :=
    fun _ _ _ _ h run => (every_return h run).2.status
  have outputProof : ByteResult (registered os) :=
    fun _ _ _ _ h run => (every_return h run).2.memory
  have roomProof : NoRoom (registered os) := by
    intro l s es t h run
    dsimp only
    intro empty addr lo hi
    rw [outputProof l s es t h run]
    obtain ⟨heap⟩ := h.heap
    exact no_room_bytes h.leases heap empty lo hi
  have abiProof : Executions (registered os) (fun l s _ t => (registered os).returned l s t) := by
    intro _ _ _ _ h run
    have correct := (every_return h run).2
    exact ⟨correct.pc, correct.sp, correct.live.trans h.live, correct.registers, correct.vectors⟩
  have rollbackProof : Rollback (registered os) := by
    intro l s es t h run failed
    exact False.elim (failed (statusProof l s es t h run))
  have frameProof : Frame (registered os) := by
    intro l s es t h run addr untouched
    rw [outputProof l s es t h run]
    exact output_frame _ _ untouched
  have traceProof : Trace (registered os) := by
    intro l l' s s' es es' t t' h h' run run' sameKey
    change es = es'
    rw [(every_return h run).1, (every_return h' run').1]
    exact public_trace sameKey
  have dataProof : Executions (registered os) (fun l s es _ =>
      ∀ e ∈ es, permitted (buffers l.actualEntry s) image.length 0 e) :=
    fun _ _ _ _ h run => (every_return h run).2.access
  have existsProof : ∀ l s, LoadedEntry l s → ∃ es t, (registered os).run l s es t := by
    intro l s h
    obtain ⟨t, correct⟩ := realizes_reference h
    exact ⟨_, t, correct.run, correct.pc⟩
  have boundsProof : Executions (registered os) (fun _ _ es _ => es.length ≤ 1400) :=
    fun _ _ _ _ h run => (every_return h run).2.bound
  have effectsProof : Executions (registered os) (fun l _ es _ => (registered os).externalActions l es = []) :=
    fun _ _ _ _ _ run => no_interaction run
  have independentProof : Executions (registered os) (fun l s _ t =>
      let p := buffers l.actualEntry s
      ∀ j < 8, bytes t.mem (p.payload.toNat + j) =
        (EthLib.Base.ByteOrder.toLE 8 (expected (bytes s.initial.mem) p).payload).getD j 0) := by
    intro l s es t h run
    dsimp only
    intro j bound
    have mem := (every_return h run).2.memory
    rw [mem]
    exact payload_byte _ _ bound
  have timingProof : ∀ (cost : Event → Nat) (retire : Nat),
      Observation (registered os) (fun es => es.length * retire + (es.map cost).sum) := by
    intro cost retire l l' s s' es es' t t' h h' run run' sameKey
    have traceEq : es = es' := traceProof l l' s s' es es' t t' h h' run run' sameKey
    rw [traceEq]
  constructor
  · exact statusProof
  · exact roomProof
  · exact outputProof
  · exact independentProof
  · exact rollbackProof
  · exact ⟨roomProof, outputProof⟩
  · exact ⟨frameProof, dataProof⟩
  · exact ⟨⟨frameProof, dataProof⟩, effectsProof⟩
  · exact ⟨⟨existsProof, boundsProof⟩, effectsProof⟩
  · exact effectsProof
  · exact effectsProof
  · exact effectsProof
  · exact effectsProof
  · exact effectsProof
  · exact ⟨Quic.Put24.Contract.direct_target_after_slide _, abiProof⟩
  · exact ⟨⟨frameProof, dataProof⟩, effectsProof⟩
  · exact effectsProof
  · exact ⟨existsProof, boundsProof⟩
  · exact ⟨⟨existsProof, boundsProof⟩, effectsProof⟩
  · exact ⟨outputProof, frameProof⟩
  · exact traceProof
  · exact traceProof
  · exact timingProof
  · exact ⟨outputProof, frameProof⟩
  · exact timingProof
  · exact effectsProof
  · exact ⟨rollbackProof, effectsProof⟩
  · exact effectsProof
  · exact effectsProof

theorem linux_equal : LinuxExpected := baseline .linux
theorem macos_equal : MacosExpected := baseline .macos
theorem windows_equal : WindowsExpected := baseline .windows

end Quic.HeapAlloc.ARM64
