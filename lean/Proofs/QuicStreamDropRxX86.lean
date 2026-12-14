import Proofs.QuicStreamDropRxX86Execute

namespace Quic.StreamDropRx.X86_64

open X86 Quic.Baseline Quic.StreamDropRx.Registered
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

theorem as_run {os : OS} {l : Load os.profile} {a : Invocation os} {r : Cpu} {es : List Event}
    (entry : Loaded l a) (behavior : Behavior a r es) : run l a es r := by
  obtain ⟨_, _, _, _, loop⟩ := behavior.loop
  have path := behavior.checked.steps
  rw [buffer_entry entry] at path
  exact ⟨path, loop.ret.trans (buffer_return entry)⟩

theorem arbitrary {os : OS} {l : Load os.profile} {a : Invocation os} {r : Cpu} {es : List Event}
    (entry : Loaded l a) (provided : run l a es r) : Behavior a r es := by
  obtain ⟨other, u, witness⟩ := witness entry
  obtain ⟨_, _, _, _, loop⟩ := witness.loop
  have path := provided.1
  rw [← buffer_entry entry] at path
  have ret : r.rip = (buffers a).ret := provided.2.trans (buffer_return entry).symm
  obtain ⟨rfl, rfl⟩ := first_return_unique entry.geometry path witness.checked.steps ret loop.ret
  exact witness

theorem publicCanonical {p p' : Buffers} {stream stream' : Nat}
    {m m' : Bytes} {h : Heap m p.extent} {h' : Heap m' p'.extent}
    {x x' : List Nat} {es es' : List Event}
    (a : Canonical p stream h x es) (b : Canonical p' stream' h' x' es')
    (ptr : p = p') (streams : stream = stream') (offsets : x = x')
    (start : h.start = h'.start) (top : h.top = h'.top)
    (members : ∀ q, q ∈ h.blocks ↔ q ∈ h'.blocks) (lists : h.freeList = h'.freeList) :
    es = es' := by
  subst p' stream' x'
  exact a.unique b ⟨start, top, members, lists⟩

set_option maxHeartbeats 1200000 in
theorem public_trace (os : OS) : sameObservation (registered os) id := by
  intro l a es r l' a' es' r' e run e' run' key
  change es = es'
  obtain ⟨tail, _, _, ea, aLoop⟩ := (arbitrary e run).loop
  obtain ⟨tail', _, _, eb, bLoop⟩ := (arbitrary e' run').loop
  have keyEq : publicKey a.input = publicKey a'.input := key
  have ptrProjection := congrArg Public.buffers keyEq
  have streamProjection := congrArg Public.stream keyEq
  have ofsProjection := congrArg Public.offsets keyEq
  have startProjection := congrArg Public.heapStart keyEq
  have topProjection := congrArg Public.heapTop keyEq
  have topologyProjection := congrArg Public.topology keyEq
  have listsProjection := congrArg Public.lists keyEq
  simp only [publicKey] at ptrProjection streamProjection ofsProjection startProjection topProjection topologyProjection listsProjection
  have eq := publicCanonical (h := a.input.heap) (h' := a'.input.heap) aLoop.trace bLoop.trace
    ptrProjection streamProjection ofsProjection startProjection topProjection
    (fun q => Iff.of_eq (congrFun topologyProjection q)) listsProjection
  have pointers : buffers a = buffers a' := ptrProjection
  rw [ea, eb, pointers, eq]

theorem reference_result (os : OS) : referenceResult (registered os) := by
  intro l a es r e run
  obtain ⟨_, effects, final, _, loop⟩ := (arbitrary e run).loop
  exact ⟨effects, final, loop.reference.contents, loop.view, loop.reference.capacity⟩

theorem ownership (os : OS) : allocatorOwnership (registered os) := by
  intro l a es r e run
  obtain ⟨_, _, _, _, loop⟩ := (arbitrary e run).loop
  obtain ⟨h, start, top, transferred⟩ := loop.reference.allocator
  have headFits := streamHeadFits a
  exact ⟨viewHeap h loop.view, start, top, transferred,
    (view_read loop.view headFits).trans loop.reference.head⟩

theorem status (os : OS) : Executions (registered os) (fun _ _ _ r => r.regs.rax = StreamDropRx.status) := by
  intro l a es r e run
  obtain ⟨_, _, _, _, loop⟩ := (arbitrary e run).loop
  exact loop.status

theorem protected_mem (os : OS) : protectedBytes (registered os) := by
  intro l a es r e run
  dsimp only
  intro v state stack
  obtain ⟨_, _, _, _, loop⟩ := (arbitrary e run).loop
  change bytes r.mem v.toNat = bytes a.initial.mem v.toNat
  rw [bytes_address, bytes_address, loop.mem _ (Or.elim · state stack)]

theorem input_unchanged (os : OS) :
    Executions (registered os) (fun _ a _ r =>
      ∀ i < 8, bytes r.mem ((buffers a).offset.toNat + i) = bytes a.initial.mem ((buffers a).offset.toNat + i)) := by
  intro l a es r e run i fit
  let p := buffers a
  have geo : Geometry os.profile p := e.geometry
  let addr := p.offset + BitVec.ofNat 64 i
  have inside := address_inside p.offset geo.offsetValid (show i < p.offsetRegion.size from fit)
  have exactAddr : addr.toNat = p.offset.toNat + i :=
    Quic.HeapAlloc.Registered.offset_nat geo.offsetValid (w := 1) (by change i + 1 ≤ 8; omega) (by decide)
  rw [← exactAddr]
  apply protected_mem os l a es r e run addr
  · exact fun b => geo.argumentsApart _ b inside
  · intro b
    have stack : (p.stackRead os.profile).Contains addr := by
      exact write_is_readable_stack os p addr b
    exact geo.offsetApart (p.stackRead os.profile) (by simp) _ inside stack

theorem no_op (os : OS) :
    Executions (registered os) (fun _ a _ r => a.input.offsets = [] → stateUnchanged (registered os) a r) := by
  intro l a es r e run empty
  obtain ⟨_, _, _, _, loop⟩ := (arbitrary e run).loop
  have result := loop.reference.contents
  rw [empty] at result
  cases result
  exact loop.view


theorem event_width {base callee : Address} {s t : Cpu} {events : List Event}
    (path : Steps base callee events s t) : ∀ e ∈ events, 0 < e.width := by
  have wrap : ∀ off ∈ x86Sites, 0 < width off := by decide +kernel
  have heap : ∀ off ∈ Quic.HeapFree.X86_64.sites, 0 < Quic.HeapFree.X86_64.width off := by decide +kernel
  induction path with
  | stop => simp
  | wrapper site _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact wrap _ site) (ih e)
  | callee site _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact heap _ site) (ih e)

theorem no_external {os : OS} {l : Load os.profile} {a : Invocation os} {r : Cpu} {es : List Event}
    (entry : Loaded l a) (provided : run l a es r) :
    actions os.profile (buffers a) es = [] := by
  have h := arbitrary entry provided
  have widths := event_width h.checked.steps
  unfold actions
  apply List.filterMap_eq_nil_iff.mpr
  intro event member
  have width := widths event member
  have safe := (h.scope event member).1
  have hit (r : Region) (outside : inside r event.pc event.width) :
      r.base.toNat ≤ event.pc.toNat ∧ event.pc.toNat < r.base.toNat + r.size := by
    have fit := outside.2
    exact ⟨outside.1, by omega⟩
  rcases safe with wrap | callee
  · simp [hit _ wrap]
  · simp [hit _ callee]

set_option maxHeartbeats 1000000 in
theorem implements (os : OS) : Equal (requirements (registered os)) := by
  let m := registered os
  have ref := reference_result os
  have bytes := protected_mem os
  have ret := status os
  have trace := public_trace os
  have footprint : protectedBytes m ∧ Executions m (fun _ a es _ =>
      Geometry os.profile (buffers a) ∧ ∀ e ∈ es, eventAllowed os.profile (buffers a) e) := by
    exact ⟨bytes, fun _ _ _ _ e run => ⟨e.geometry, (arbitrary e run).scope⟩⟩
  have progress : (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
      Executions m (fun _ a es _ => es.length ≤ 32 + 2424 * a.input.offsets.length) := by
    refine ⟨?_, fun _ _ _ _ e run => (arbitrary e run).bound⟩
    intro l a e
    obtain ⟨es, r, ran⟩ := witness e
    exact ⟨es, r, as_run e ran⟩
  have rollback : Executions m (fun _ a _ r => r.regs.rax ≠ StreamDropRx.status → stateUnchanged m a r) :=
    fun l a es r e run fail => False.elim (fail (ret l a es r e run))
  have safe : Executions m m.callsValid := by
    intro l a es r e ran pre post s split path _ eq
    have h := (arbitrary e ran).checked
    rw [split] at h
    rw [← buffer_entry e] at path
    exact (h.cut e.geometry path) eq
  have abi : Executions m (fun l a _ r => m.abi l a r) := by
    intro l a es r e run
    obtain ⟨_, _, _, _, loop⟩ := (arbitrary e run).loop
    exact ⟨run.2, loop.sp, loop.live, loop.regs, loop.env⟩
  have timing : ∀ (cost : Event → Nat) (retire : Nat), sameObservation m
      (fun es => es.length * retire + (es.map cost).sum) := by
    intro cost retire l a es r l' a' es' r' e run e' run' key
    have same : es = es' := trace l a es r l' a' es' r' e run e' run' key
    rw [same]
  have external : Executions m (fun _ a es _ => actions os.profile (buffers a) es = []) := by
    intro l a es r e run
    exact no_external e run
  have distinct : Executions m (fun _ a _ _ => a.input.offsets.Nodup) :=
    fun _ a _ _ _ _ => a.input.chain.distinct
  exact ⟨ret, ref, ref, input_unchanged os, rollback, ⟨ref, no_op os⟩, footprint,
    ⟨ownership os, bytes⟩, ⟨progress, external⟩, external, external, distinct, external,
    safe, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, external⟩, external, progress,
    ⟨progress, external⟩, ⟨ref, bytes⟩, trace, trace, timing, ⟨ref, bytes⟩, timing,
    external, ⟨rollback, external⟩, external, external⟩

theorem linux_equal : LinuxExpected := implements .linux
theorem windows_equal : WindowsExpected := implements .windows
theorem macos_equal : MacosExpected := implements .macos

end Quic.StreamDropRx.X86_64
