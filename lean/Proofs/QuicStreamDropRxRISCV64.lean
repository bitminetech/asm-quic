import Proofs.QuicStreamDropRxRISCV64Execute

noncomputable section
namespace Quic.StreamDropRx.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDropRx.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.Put24.Contract (direct_target_after_slide)
open Quic.HeapFree (allocatedBlock)

structure Behavior (a : Invocation) (r : RAMMachine) (es : List Event) : Prop where
  loop : ∃ tail effects final u, es = startTrace (buffers a) ++ tail ∧
    LoopResult a.input.heap a.input.offsets u r tail effects final
  checked : Checked (CallSafe a) (buffers a).entry (buffers a).heapEntry es a.initial r
  scope : ∀ e ∈ es, eventAllowed .linuxRV (buffers a) e
  bound : es.length ≤ 32 + 2424 * a.input.offsets.length

theorem witness {l : Load .linuxRV} {a : Invocation} (entry : Loaded l a) :
    ∃ es r, Behavior a r es := by
  let p := buffers a
  have geo : Geometry .linuxRV p := entry.geometry

  obtain ⟨u,path,atLoop,ctl,view⟩ := prologue entry
  rw [← buffer_entry entry] at path
  obtain ⟨r,tail,effects,final,result⟩ :=
    execute_loop entry ctl atLoop a.input.heap a.input.stream a.input.chain view
  have sites : Sites p (startTrace p) [0,2,4,8,10,12] := rfl
  have start := Checked.noCalls path (sites_away geo sites (by decide)) result.run.head
  refine ⟨_,r,⟨⟨tail,effects,final,u,rfl,result⟩,start.append result.run,?_,?_⟩⟩
  · intro ev hit
    exact (List.mem_append.mp hit).elim (prologue_scope geo ev) (result.allowedEvents ev)
  · rw [List.length_append]
    change 6 + tail.length ≤ _
    have bound := result.bound
    omega

theorem as_run {l : Load .linuxRV} {a : Invocation} {r : RAMMachine} {es : List Event}
    (entry : Loaded l a) (behavior : Behavior a r es) : run l a es (a,r) := by
  obtain ⟨_,_,_,_,_,loop⟩ := behavior.loop
  have path := behavior.checked.steps
  rw [buffer_entry entry] at path
  exact ⟨rfl,path,loop.ret.trans (congrArg some (buffer_return entry))⟩

theorem arbitrary {l : Load .linuxRV} {a : Invocation} {r : Invocation × RAMMachine} {es : List Event}
    (entry : Loaded l a) (provided : run l a es r) : Behavior a r.2 es := by
  obtain ⟨other,u,witness⟩ := witness entry
  obtain ⟨_,_,_,_,_,loop⟩ := witness.loop
  have path := provided.2.1
  rw [← buffer_entry entry] at path
  have ret : r.2.regs.get? .PC = some (buffers a).ret := by rw [buffer_return entry]; exact provided.2.2
  obtain ⟨rfl,same⟩ := first_return_unique entry.geometry path witness.checked.steps ret loop.ret
  rw [same]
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
theorem public_trace : sameObservation (registered) id := by
  intro l a es r l' a' es' r' e run e' run' key
  change es = es'
  obtain ⟨tail, _, _, _, ea, aLoop⟩ := (arbitrary e run).loop
  obtain ⟨tail', _, _, _, eb, bLoop⟩ := (arbitrary e' run').loop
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

theorem reference_result : referenceResult (registered) := by
  intro l a es r e run
  obtain ⟨_, effects, final, _, _, loop⟩ := (arbitrary e run).loop
  refine ⟨effects, final, loop.reference.contents, ?_, loop.reference.capacity⟩
  change ∀ i < a.extent, stateBytes (bytes r.1 r.2) (buffers a) i = final i
  rw [show r.1 = a from run.1]; exact loop.view

theorem ownership : allocatorOwnership (registered) := by
  intro l a es r e run
  obtain ⟨_, _, _, _, _, loop⟩ := (arbitrary e run).loop
  obtain ⟨h, start, top, transferred⟩ := loop.reference.allocator
  have headFits := streamHeadFits a
  rcases r with ⟨v,t⟩
  have eq : v = a := run.1
  subst v
  exact ⟨viewHeap h loop.view, start, top, transferred,
    (view_read loop.view headFits).trans loop.reference.head⟩

theorem status : Executions (registered) (fun _ _ _ r => reg r.2 .x10 = StreamDropRx.status) := by
  intro l a es r e run
  obtain ⟨_, _, _, _, _, loop⟩ := (arbitrary e run).loop
  exact loop.status

theorem protected_mem : protectedBytes (registered) := by
  intro l a es r e run
  dsimp only
  intro v state stack
  obtain ⟨_, _, _, _, _, loop⟩ := (arbitrary e run).loop
  change bytes r.1 r.2 v.toNat = bytes a a.initial v.toNat
  rw [show r.1 = a from run.1]
  exact loop.mem _ (Or.elim · state stack)

theorem input_unchanged :
    Executions (registered) (fun _ a _ r =>
      ∀ i < 8, bytes r.1 r.2 ((buffers a).offset.toNat + i) = bytes a a.initial ((buffers a).offset.toNat + i)) := by
  intro l a es r e run i fit
  let p := buffers a
  have geo : Geometry .linuxRV p := e.geometry
  let addr := p.offset + BitVec.ofNat 64 i
  have inside := address_inside _ geo.offsetValid (show i < p.offsetRegion.size from fit)
  have exactAddr : addr.toNat = p.offset.toNat + i :=
    Quic.HeapAlloc.Registered.offset_nat geo.offsetValid (w := 1) (by change i + 1 ≤ 8; omega) (by decide)
  rw [← exactAddr]
  apply protected_mem l a es r e run addr
  · exact fun b => geo.argumentsApart _ b inside
  · intro b
    have stack : (p.stackRead .linuxRV).Contains addr := by
      exact b
    exact geo.offsetApart (p.stackRead .linuxRV) (by simp) _ inside stack

theorem no_op :
    Executions (registered) (fun _ a _ r => a.input.offsets = [] → stateUnchanged (registered) a r) := by
  intro l a es r e run empty
  obtain ⟨_, _, _, _, _, loop⟩ := (arbitrary e run).loop
  have result := loop.reference.contents
  rw [empty] at result
  cases result
  change ∀ i < a.extent, stateBytes (bytes r.1 r.2) (buffers a) i = _
  rw [show r.1 = a from run.1]; exact loop.view


theorem event_width {base callee : Address} {s t : RAMMachine} {events : List Event}
    (path : Steps base callee events s t) : ∀ e ∈ events, 0 < e.width := by

  induction path with
  | stop => simp
  | @wrapper _ _ _ off _ _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact (width_bound (address base off) off).1) (ih e)
  | @callee _ _ _ off _ _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact (Quic.HeapFree.RISCV64.fetch_width_bounds (address callee off) off).1) (ih e)

theorem no_external {l : Load .linuxRV} {a : Invocation} {r : Invocation × RAMMachine} {es : List Event}
    (entry : Loaded l a) (provided : run l a es r) :
    actions .linuxRV (buffers a) es = [] := by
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
theorem implements : Equal (requirements (registered)) := by
  let m := registered
  have ref := reference_result
  have bytes := protected_mem
  have ret := status
  have trace := public_trace
  have footprint : protectedBytes m ∧ Executions m (fun _ a es _ =>
      Geometry .linuxRV (buffers a) ∧ ∀ e ∈ es, eventAllowed .linuxRV (buffers a) e) := by
    exact ⟨bytes, fun _ _ _ _ e run => ⟨e.geometry, (arbitrary e run).scope⟩⟩
  have progress : (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
      Executions m (fun _ a es _ => es.length ≤ 32 + 2424 * a.input.offsets.length) := by
    refine ⟨?_, fun _ _ _ _ e run => (arbitrary e run).bound⟩
    intro l a e
    obtain ⟨es, r, ran⟩ := witness e
    exact ⟨es, (a,r), as_run e ran⟩
  have rollback : Executions m (fun _ a _ r => reg r.2 .x10 ≠ StreamDropRx.status → stateUnchanged m a r) :=
    fun l a es r e run fail => False.elim (fail (ret l a es r e run))
  have safe : Executions m m.callsValid := by
    intro l a es r e ran pre post s split path _ eq
    have h := (arbitrary e ran).checked
    rw [split] at h
    rw [← buffer_entry e] at path
    exact (h.cut e.geometry path) eq
  have abi : Executions m (fun l a _ r => m.abi l a r) := by
    intro l a es r e run
    obtain ⟨_, _, _, _, _, loop⟩ := (arbitrary e run).loop
    exact ⟨run.2.2, loop.abi⟩
  have timing : ∀ (cost : Event → Nat) (retire : Nat), sameObservation m
      (fun es => es.length * retire + (es.map cost).sum) := by
    intro cost retire l a es r l' a' es' r' e run e' run' key
    have same : es = es' := trace l a es r l' a' es' r' e run e' run' key
    rw [same]
  have external : Executions m (fun _ a es _ => actions .linuxRV (buffers a) es = []) := by
    intro l a es r e run
    exact no_external e run
  have distinct : Executions m (fun _ a _ _ => a.input.offsets.Nodup) :=
    fun _ a _ _ _ _ => a.input.chain.distinct
  exact ⟨ret, ref, ref, input_unchanged, rollback, ⟨ref, no_op⟩, footprint,
    ⟨ownership, bytes⟩, ⟨progress, external⟩, external, external, distinct, external,
    safe, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, external⟩, external, progress,
    ⟨progress, external⟩, ⟨ref, bytes⟩, trace, trace, timing, ⟨ref, bytes⟩, timing,
    external, ⟨rollback, external⟩, external, external⟩


theorem linux_equal : LinuxExpected := implements

end Quic.StreamDropRx.RISCV64
