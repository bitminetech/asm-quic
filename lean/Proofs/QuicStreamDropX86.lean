import Proofs.QuicStreamDropX86Assemble

namespace Quic.StreamDrop.X86_64

open X86 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false


open Quic.Put24.Contract (direct_target_after_slide)
open Quic.HeapFree.Registered (inside)

theorem status (os : OS) : Executions (registered os) (fun _ _ _ r => r.regs.rax = StreamDrop.status) := by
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
  change bytes r.mem v.toNat = bytes a.initial.mem v.toNat
  rw [bytes_address, bytes_address, frame _ (fun bad => bad ok)]

theorem input_unchanged (os : OS) :
    Executions (registered os) (fun _ a _ r =>
      ∀ i < 8, bytes r.mem ((buffers a).offset.toNat + i) = bytes a.initial.mem ((buffers a).offset.toNat + i)) := by
  intro l a es r e run i fit
  let p := buffers a
  have geo : Geometry os.profile p := e.loaded.geometry
  let addr := p.offset + BitVec.ofNat 64 i
  have inside := address_inside p.offset geo.offsetValid (show i < p.offsetRegion.size from fit)
  have exactAddr : addr.toNat = p.offset.toNat + i :=
    Quic.HeapAlloc.Registered.offset_nat geo.offsetValid (w := 1) (by change i + 1 ≤ 8; omega) (by decide)
  rw [← exactAddr]
  apply protected_mem os l a es r e run addr
  refine ⟨?_,?_,?_⟩
  · exact fun b => geo.argumentsApart _ b inside
  · intro b
    have stack : (p.stackRead os.profile).Contains addr := by
      exact write_is_readable_stack os p addr b
    exact geo.offsetApart (p.stackRead os.profile) (by simp) _ inside stack
  · intro b
    obtain ⟨_,access⟩ := e.access
    apply access.dispatch.room.arguments _ inside
    exact StreamDropRx.X86_64.write_is_readable_stack os _ addr b

theorem sameShape {p p' : Buffers} {m m' : Bytes}
    (i : Input m p) (j : Input m' p') {es es' : List Event}
    (eq : publicKey i = publicKey j)
    (x : FullTrace os p (offsetWord m p) i.heap i.offsets i.receive
      (receiveDone (stateBytes m p) (offsetWord m p)) es)
    (y : FullTrace os p' (offsetWord m' p') j.heap j.offsets j.receive
      (receiveDone (stateBytes m' p') (offsetWord m' p')) es') : es = es' := by
  simp only [publicKey, Public.mk.injEq] at eq
  obtain ⟨ptr,stream,tx,rx,flag,start,top,members,lists⟩ := eq
  exact FullTrace.unique x y ptr stream tx rx flag start top
    (fun b => Iff.of_eq (congrFun members b)) lists

theorem public_trace (os : OS) : sameObservation (registered os) id := by
  intro l a es r l' a' es' r' e run e' run' key
  change es = es'
  exact sameShape (p := buffers a) (p' := buffers a') a.input a'.input key
    (arbitrary e run).trace (arbitrary e' run').trace

theorem event_width {base recv callee : Address} {s t : Cpu} {events : List Event}
    (path : FullSteps base recv callee events s t) : ∀ e ∈ events, 0 < e.width := by
  have wrap : ∀ off ∈ x86Sites, 0 < width off := by decide +kernel
  have heap : ∀ off ∈ Quic.HeapFree.X86_64.sites, 0 < Quic.HeapFree.X86_64.width off := by decide +kernel
  have recvOk : ∀ off ∈ StreamDropRx.Registered.x86Sites, 0 < StreamDropRx.X86_64.width off := by decide +kernel
  induction path with
  | stop => simp
  | wrapper site _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact wrap _ site) (ih e)
  | callee site _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact heap _ site) (ih e)
  | receiver site _ _ _ _ ih =>
    intro e mem
    exact (List.mem_cons.mp mem).elim (fun eq => by subst e; exact recvOk _ site) (ih e)

theorem no_external {os : OS} {l : Load os.profile} {a : Invocation os} {r : Cpu} {es : List Event}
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
    exact ⟨outside.1, by omega⟩
  rcases safe with ⟨wrap | callee,_⟩ | ⟨child | heap,_⟩
  · simp [hit _ wrap]
  · simp [hit _ callee]
  · simp [hit _ child]
  · have fitted : inside ((buffers a).callee os.profile) event.pc event.width := heap
    simp [hit _ fitted]

theorem implements (os : OS) : Equal (requirements (registered os)) := by
  let m := registered os
  have ref := reference_result os
  have bytes := protected_mem os
  have ret := status os
  have trace := public_trace os
  have footprint : protectedBytes m ∧ Executions m (fun _ a es _ =>
      Geometry os.profile (buffers a) ∧ Room os.profile (buffers a) ∧ ∀ e ∈ es, inScope os.profile (buffers a) e) := by
    refine ⟨bytes, ?_⟩
    intro l a es r e run
    obtain ⟨_,acc⟩ := e.access
    exact ⟨e.loaded.geometry,acc.dispatch.room,(arbitrary e run).scope⟩
  have progress : (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
      Executions m (fun _ a es _ => es.length ≤ 96 + 2424 * (a.input.offsets.length + a.input.receive.length)) := by
    refine ⟨?_, fun _ _ _ _ e run => (arbitrary e run).bound⟩
    intro l a e
    obtain ⟨es, r, ran⟩ := total e
    exact ⟨es, r, ran.path⟩
  have rollback : Executions m (fun _ a _ r => r.regs.rax ≠ StreamDrop.status → stateUnchanged m a r) :=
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
  have distinct : Executions m (fun _ a _ _ => (a.input.offsets ++ a.input.receive).Nodup) :=
    fun _ a _ _ _ _ => a.input.exclusive
  exact ⟨ret, ref, ref, input_unchanged os, rollback, ref, footprint,
    ⟨ref, bytes⟩, ⟨progress, external⟩, external, external, distinct, external,
    safe, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, external⟩, external, progress,
    ⟨progress, external⟩, ⟨ref, bytes⟩, trace, trace, timing, ⟨ref, bytes⟩, timing,
    external, ⟨rollback, external⟩, external, external⟩

theorem linux_equal : LinuxExpected := implements .linux
theorem windows_equal : WindowsExpected := implements .windows
theorem macos_equal : MacosExpected := implements .macos

end Quic.StreamDrop.X86_64
