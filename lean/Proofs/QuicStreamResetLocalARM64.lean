import Proofs.QuicStreamResetLocalARM64Total

namespace Quic.StreamResetLocal.ARM64

open Arm64 Quic.Baseline Quic.StreamResetLocal.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc.Registered (offset_in)


open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxHeartbeats 2400000

open Quic.Put24.Contract (direct_target_after_slide)
open Quic.HeapFree.Registered (inside)

theorem status (os : OS) : Executions (registered os) (fun _ _ _ r => reg r 0 = StreamResetLocal.status) := by
  intro l a es r e run
  exact (arbitrary e run).status

theorem reference_result (os : OS) : referenceResult (registered os) := by
  intro l a es r e run
  exact (arbitrary e run).result

theorem protected_mem (os : OS) : protectedBytes (registered os) := by
  intro l a es r e run
  dsimp only
  intro v ok
  have frame := (arbitrary e run).memory
  change StreamDrop.ARM64.bytes r.mem v.toNat = StreamDrop.ARM64.bytes a.initial.mem v.toNat
  rw [bytes_address, bytes_address, frame.outside _ (fun bad => bad ok)]

theorem input_unchanged (os : OS) : Executions (registered os) (fun _ a _ r =>
    ∀ v ∈ [(buffers a).offset,(buffers a).error], ∀ i < 8,
      bytes r.mem (v.toNat + i) = bytes a.initial.mem (v.toNat + i)) := by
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
  apply protected_mem os l a es r e ran (v + BitVec.ofNat 64 i)
  apply g.inputKept
  have hit := within valid (i := i) fit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact Or.inl hit
  · exact Or.inr hit

theorem public_trace (os : OS) : sameObservation (registered os) id := by
  intro l a es r l' a' es' r' e ran e' ran' key
  change es = es'
  have trace := (arbitrary e ran).trace
  change publicKey a.input = publicKey a'.input at key
  rw [key] at trace
  exact shapeUnique trace (arbitrary e' ran').trace

theorem event_width {base drop recv callee : Address} {s t : State} {events : List Event}
    (path : FullSteps base drop recv callee events s t) : ∀ e ∈ events, e.width = 4 := by
  induction path with
  | stop => simp
  | wrapper _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; rfl) (ih e)
  | drop _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; rfl) (ih e)
  | callee _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; rfl) (ih e)
  | receiver _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; rfl) (ih e)

theorem no_external {os : OS} {l : Load os.profile} {a : Invocation os} {r : State} {es : List Event}
    (entry : Ready l a) (provided : run l a es r) :
    allActions os.profile (buffers a) es = [] := by
  have h := arbitrary entry provided
  have widths := event_width provided.1
  unfold allActions
  apply List.filterMap_eq_nil_iff.mpr
  intro event member
  have width := widths event member
  have safe := h.scope event member
  have hit (r : Region) (outside : inside r event.pc event.width) :
      r.base.toNat ≤ event.pc.toNat ∧ event.pc.toNat < r.base.toNat + r.size := by
    have fit := outside.2
    rw [width] at fit
    exact ⟨outside.1, by omega⟩
  rcases safe with ⟨localHit,_⟩ | ⟨wrap | callee,_⟩ | ⟨child | heap,_⟩
  · simp [hit _ localHit]
  · simp [hit _ wrap]
  · simp [hit _ callee]
  · have fit : inside (((buffers a).receiver os.profile).code os.profile) event.pc event.width := child
    simp [hit _ fit]
  · have fit : inside (((buffers a).drop os.profile).callee os.profile) event.pc event.width := heap
    simp [hit _ fit]

theorem implements (os : OS) : Equal (requirements (registered os)) := by
  let m := registered os
  have ref := reference_result os
  have bytes := protected_mem os
  have ret := status os
  have trace := public_trace os
  have footprint : protectedBytes m ∧ Executions m (fun _ a es _ =>
      Geometry os.profile (buffers a) ∧ ∀ e ∈ es, inScope os.profile (buffers a) e) := by
    refine ⟨bytes, ?_⟩
    intro l a es r e run
    exact ⟨e.loaded.geometry,(arbitrary e run).scope⟩
  have progress : (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
      Executions m (fun _ a es _ => es.length ≤ 128 + 2424 * (a.input.tx.length + a.input.rx.length)) := by
    refine ⟨?_, fun _ _ _ _ e run => (arbitrary e run).bound⟩
    intro l a e
    obtain ⟨es, r, ran⟩ := total e
    exact ⟨es, r, ran.path⟩
  have rollback : Executions m (fun _ a _ r => reg r 0 ≠ StreamResetLocal.status → stateUnchanged m a r) :=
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
  have external : Executions m (fun _ a es _ => allActions os.profile (buffers a) es = []) := by
    intro l a es r e run
    exact no_external e run
  have distinct : Executions m (fun _ a _ _ => (a.input.tx ++ a.input.rx).Nodup) :=
    fun _ a _ _ _ _ => a.input.exclusive
  exact ⟨ret, ref, ref, input_unchanged os, rollback, ref, footprint,
    ⟨ref, bytes⟩, ⟨progress, external⟩, external, external, distinct, external,
    safe, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, external⟩, external, progress,
    ⟨progress, external⟩, ⟨ref, bytes⟩, trace, trace, timing, ⟨ref, bytes⟩, timing,
    external, ⟨rollback, external⟩, external, external⟩

theorem linux_equal : LinuxExpected := implements .linux
theorem windows_equal : WindowsExpected := implements .windows
theorem macos_equal : MacosExpected := implements .macos

end Quic.StreamResetLocal.ARM64
