import Proofs.QuicStreamResetLocalRISCV64Total

noncomputable section
namespace Quic.StreamResetLocal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (direct_target_after_slide)
open Quic.HeapFree.Registered (inside)

theorem status : Executions (registered) (fun _ _ _ r => reg r.2 .x10 = StreamResetLocal.status) := by
  intro l a es r e run
  exact (arbitrary e run).status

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
  have frame := (arbitrary e run).memory
  change bytes r.1 r.2 v.toNat = bytes a a.initial v.toNat
  rw [show r.1 = a from run.1]
  exact frame _ (fun bad => bad ok)

theorem input_unchanged : Executions registered (fun _ a _ r =>
    ∀ v ∈ [(buffers a).offset,(buffers a).error], ∀ i < 8,
      bytes r.1 r.2 (v.toNat + i) = bytes a a.initial (v.toNat + i)) := by
  intro l a es r e ran v member i fit
  have g := e.loaded.geometry
  have valid : (Region.mk v 8).Valid := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact g.offsetValid
    · exact g.errorValid
  have nat : (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    Quic.HeapAlloc.Registered.offset_nat valid (d := i) (w := 1) fit (by decide)
  rw [← nat]
  apply protected_mem l a es r e ran (v + BitVec.ofNat 64 i)
  apply g.inputKept
  have hit := within valid (i := i) fit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact Or.inl hit
  · exact Or.inr hit

theorem public_trace : sameObservation registered id := by
  intro l a es r l' a' es' r' e ran e' ran' key
  change es = es'
  have trace := (arbitrary e ran).trace
  change publicKey a.input = publicKey a'.input at key
  rw [key] at trace
  exact shapeUnique trace (arbitrary e' ran').trace

theorem event_width {base drop recv callee : Address} {s t : RAMMachine} {events : List Event}
    (path : FullSteps base drop recv callee events s t) : ∀ e ∈ events, 0 < e.width := by

  induction path with
  | stop => simp
  | @wrapper _ _ _ off _ _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact (width_bound (address base off) off).1) (ih e)
  | @drop _ _ _ off _ _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact (StreamDrop.RISCV64.width_bound (address drop off) off).1) (ih e)
  | @callee _ _ _ off _ _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact (Quic.HeapFree.RISCV64.fetch_width_bounds (address callee off) off).1) (ih e)
  | @receiver _ _ _ off _ _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact (StreamDropRx.RISCV64.width_bound (address recv off) off).1) (ih e)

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
  rcases safe with ⟨localHit,_⟩ | ⟨wrap | callee,_⟩ | ⟨child | heap,_⟩
  · simp [hit _ localHit]
  · simp [hit _ wrap]
  · simp [hit _ callee]
  · have fit : inside (((buffers a).receiver .linuxRV).code .linuxRV) event.pc event.width := child
    simp [hit _ fit]
  · have fit : inside (((buffers a).drop .linuxRV).callee .linuxRV) event.pc event.width := heap
    simp [hit _ fit]

theorem implements : Equal (requirements (registered)) := by
  let m := registered
  have ref := reference_result
  have bytes := protected_mem
  have ret := status
  have trace := public_trace
  have footprint : protectedBytes m ∧ Executions m (fun _ a es _ =>
      Geometry .linuxRV (buffers a) ∧ ∀ e ∈ es, inScope .linuxRV (buffers a) e) := by
    refine ⟨bytes, ?_⟩
    intro l a es r e run
    exact ⟨e.loaded.geometry,(arbitrary e run).scope⟩
  have progress : (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
      Executions m (fun _ a es _ => es.length ≤ 128 + 2424 * (a.input.tx.length + a.input.rx.length)) := by
    refine ⟨?_, fun _ _ _ _ e run => (arbitrary e run).bound⟩
    intro l a e
    obtain ⟨es, r, ran⟩ := total e
    exact ⟨es, (a,r), ran.path⟩
  have rollback : Executions m (fun _ a _ r => reg r.2 .x10 ≠ StreamResetLocal.status → stateUnchanged m a r) :=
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
  have distinct : Executions m (fun _ a _ _ => (a.input.tx ++ a.input.rx).Nodup) :=
    fun _ a _ _ _ _ => a.input.exclusive
  exact ⟨ret, ref, ref, input_unchanged, rollback, ref, footprint,
    ⟨ref, bytes⟩, ⟨progress, external⟩, external, external, distinct, external,
    safe, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, external⟩, external, progress,
    ⟨progress, external⟩, ⟨ref, bytes⟩, trace, trace, timing, ⟨ref, bytes⟩, timing,
    external, ⟨rollback, external⟩, external, external⟩

theorem linux_equal : LinuxExpected := implements

end Quic.StreamResetLocal.RISCV64
