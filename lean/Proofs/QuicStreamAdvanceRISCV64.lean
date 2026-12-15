import Proofs.QuicStreamAdvanceRISCV64Assemble

noncomputable section
namespace Quic.StreamAdvance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (direct_target_after_slide)
open Quic.HeapFree.Registered (inside)

theorem status : Executions (registered) (fun _ _ _ r => reg r.2 .x10 = StreamAdvance.status) := by
  intro l a es r e run
  exact (arbitrary e run).ret

theorem reference_result : referenceResult registered := by
  intro l a es r e run
  obtain ⟨a',r⟩ := r
  have same : a' = a := run.1
  subst a'
  exact (arbitrary e run).result

theorem protected_mem : protectedBytes (registered) := by
  intro l a es r e run
  dsimp only
  intro v ok
  change bytes r.1 r.2 v.toNat = bytes a a.initial v.toNat
  rw [show r.1 = a from run.1]
  exact (arbitrary e run).outside v ok

theorem input_unchanged :
    Executions (registered) (fun _ a _ r =>
      ∀ i < 8, bytes r.1 r.2 ((buffers a).offset.toNat + i) = bytes a a.initial ((buffers a).offset.toNat + i)) := by
  intro l a es r e run i fit
  let p := buffers a
  have geo : Geometry .linuxRV p := e.loaded.geometry
  let addr := p.offset + BitVec.ofNat 64 i
  have inside := address_inside _ geo.offsetValid (show i < p.offsetRegion.size from fit)
  have exactAddr : addr.toNat = p.offset.toNat + i :=
    Quic.HeapAlloc.Registered.offset_nat geo.offsetValid (w := 1) (by change i + 1 ≤ 8; omega) (by decide)
  rw [← exactAddr]
  apply protected_mem l a es r e run addr
  refine ⟨?_,?_⟩
  · exact fun b => geo.argumentsApart _ b inside
  · intro b
    have stack : (p.stackRead .linuxRV).Contains addr := by
      exact b
    exact geo.offsetApart (p.stackRead .linuxRV) (by simp) _ inside stack

theorem public_trace : sameObservation registered id := by
  intro l a es r l' a' es' r' e run e' run' key
  have left := (arbitrary e run).log
  have right := (arbitrary e' run').log
  change publicKey a.input = publicKey a'.input at key
  rw [key] at left
  exact left.unique right

theorem event_width {base recv callee : Address} {s t : RAMMachine} {events : List Event}
    (path : FullSteps base recv callee events s t) : ∀ e ∈ events, 0 < e.width := by

  induction path with
  | stop => simp
  | @wrapper _ _ _ off _ _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact (width_bound (address base off) off).1) (ih e)
  | @callee _ _ _ off _ _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact (Quic.HeapFree.RISCV64.fetch_width_bounds (address callee off) off).1) (ih e)
  | removal _ _ _ _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | h
    case inr => exact ih e h
    simp only [removeEvent,removeWidth]
    split <;> decide

theorem no_external {l : Load .linuxRV} {a : Invocation} {r : Invocation × RAMMachine} {es : List Event}
    (entry : Ready l a) (provided : run l a es r) :
    allActions .linuxRV (buffers a) es = [] := by
  have h := arbitrary entry provided
  have widths := event_width provided.2.1
  unfold allActions
  apply List.filterMap_eq_nil_iff.mpr
  intro event member
  have width := widths event member
  have safe := h.scope event member
  have hit (r : Region) (outside : inside r event.pc event.width) :
      r.base.toNat ≤ event.pc.toNat ∧ event.pc.toNat < r.base.toNat + r.size := by
    have fit := outside.2
    exact ⟨outside.1, by omega⟩
  rcases safe.1 with wrap | callee | removal
  · simp [hit _ wrap]
  · simp [hit _ callee]
  · simp [hit _ removal]

theorem inputBound {profile : Quic.Put24.Contract.Profile} {mem : Bytes} {p : Buffers}
    {a : Input mem p} {es : List Event} (log : FullLog profile (publicKey a) es) :
    es.length ≤ 768 + 2448 * a.offsets.length := by
  apply log.length
  change (pending (offsetWord mem p) (stateBytes mem p)).length ≤ 6
  rw [size_pending]
  exact a.ackCount

theorem implements : Equal (requirements (registered)) := by
  let m := registered
  have ref := reference_result
  have bytes := protected_mem
  have ret := status
  have trace := public_trace
  have footprint : protectedBytes m ∧ Executions m (fun _ a es _ =>
      Geometry .linuxRV (buffers a) ∧ ∀ e ∈ es, eventAllowed .linuxRV (buffers a) e) := by
    refine ⟨bytes, ?_⟩
    intro l a es r e run
    exact ⟨e.loaded.geometry,(arbitrary e run).scope⟩
  have progress : (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
      Executions m (fun _ a es _ => es.length ≤ 768 + 2448 * a.input.offsets.length) := by
    refine ⟨?_, fun _ a _ _ e run => inputBound (arbitrary e run).log⟩
    intro l a e
    obtain ⟨es, r, ran⟩ := total e
    exact ⟨es, (a,r), ran.path⟩
  have rollback : Executions m (fun _ a _ r => reg r.2 .x10 ≠ StreamAdvance.status → stateUnchanged m a r) :=
    fun l a es r e run fail => False.elim (fail (ret l a es r e run))
  have safe : Executions m m.callsValid := by
    intro l a es r e ran
    exact (arbitrary e ran).calls
  have abi : Executions m (fun l a _ r => m.abi l a r) := by
    intro l a es r e run
    exact (arbitrary e run).abi
  have timing : ∀ (cost : Event → Nat) (retire : Nat), sameObservation m
      (fun es => es.length * retire + (es.map cost).sum) := by
    intro cost retire l a es r l' a' es' r' e run e' run' key
    have same : es = es' := trace l a es r l' a' es' r' e run e' run' key
    rw [same]
  have external : Executions m (fun _ a es _ => allActions .linuxRV (buffers a) es = []) := by
    intro l a es r e run
    exact no_external e run
  have distinct : Executions m (fun _ a _ _ => a.input.offsets.Nodup) :=
    fun _ a _ _ _ _ => a.input.queue.chain.distinct
  exact ⟨ret, ref, ref, input_unchanged, rollback, ref, footprint,
    ⟨ref, bytes⟩, ⟨progress, external⟩, external, external, distinct, external,
    safe, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, external⟩, external, progress,
    ⟨progress, external⟩, ⟨ref, bytes⟩, trace, trace, timing, ⟨ref, bytes⟩, timing,
    external, ⟨rollback, external⟩, external, external⟩

theorem linux_equal : LinuxExpected := implements

end Quic.StreamAdvance.RISCV64
