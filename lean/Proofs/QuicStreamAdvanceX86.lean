import Proofs.QuicStreamAdvanceX86Assemble

namespace Quic.StreamAdvance.X86_64

open X86 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false


open Quic.Put24.Contract (direct_target_after_slide)
open Quic.HeapFree.Registered (inside)

theorem status (os : OS) : Executions (registered os) (fun _ _ _ r => r.regs.rax = StreamAdvance.status) := by
  intro l a es r e run
  exact (arbitrary e run).ret

theorem reference_result (os : OS) : referenceResult (registered os) := by
  intro l a es r e run
  exact (arbitrary e run).result

theorem protected_mem (os : OS) : protectedBytes (registered os) := by
  intro l a es r e run
  dsimp only
  intro v ok
  exact (arbitrary e run).outside v ok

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
  refine ⟨?_,?_⟩
  · exact fun b => geo.argumentsApart _ b inside
  · intro b
    have stack : (p.stackRead os.profile).Contains addr := by
      exact write_is_readable_stack os p addr b
    exact geo.offsetApart (p.stackRead os.profile) (by simp) _ inside stack

theorem public_trace (os : OS) : sameObservation (registered os) id := by
  intro l a es r l' a' es' r' e run e' run' key
  have left := (arbitrary e run).log
  have right := (arbitrary e' run').log
  change publicKey a.input = publicKey a'.input at key
  rw [key] at left
  exact left.unique right

theorem event_width {base recv callee : Address} {s t : Cpu} {events : List Event}
    (path : FullSteps base recv callee events s t) : ∀ e ∈ events, 0 < e.width := by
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
  | @removal s t i _ _ site _ _ _ _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | h
    case inr => exact ih e h
    change 0 < removeWidth recv (addr recv i)
    have small := removeBound site
    have off : (addr recv i - recv).toNat = i := by
      rw [show addr recv i - recv = BitVec.ofNat 64 i by unfold addr Quic.HeapFree.X86_64.addr;bv_omega,
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    unfold removeWidth
    rw [off]
    exact (show ∀ j ∈ Quic.RangesRemove.X86_64.offsets,
      0 < ((Quic.RangesRemove.X86_64.offsets ++ [73]).find? (j < ·)).getD j - j by decide +kernel) i site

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

theorem implements (os : OS) : Equal (requirements (registered os)) := by
  let m := registered os
  have ref := reference_result os
  have bytes := protected_mem os
  have ret := status os
  have trace := public_trace os
  have footprint : protectedBytes m ∧ Executions m (fun _ a es _ =>
      Geometry os.profile (buffers a) ∧ ∀ e ∈ es, eventAllowed os.profile (buffers a) e) := by
    refine ⟨bytes, ?_⟩
    intro l a es r e run
    exact ⟨e.loaded.geometry,(arbitrary e run).scope⟩
  have progress : (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
      Executions m (fun _ a es _ => es.length ≤ 768 + 2448 * a.input.offsets.length) := by
    refine ⟨?_, fun _ a _ _ e run => inputBound (arbitrary e run).log⟩
    intro l a e
    obtain ⟨es, r, ran⟩ := total e
    exact ⟨es, r, ran.path⟩
  have rollback : Executions m (fun _ a _ r => r.regs.rax ≠ StreamAdvance.status → stateUnchanged m a r) :=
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
  have distinct : Executions m (fun _ a _ _ => a.input.offsets.Nodup) :=
    fun _ a _ _ _ _ => a.input.queue.chain.distinct
  exact ⟨ret, ref, ref, input_unchanged os, rollback, ref, footprint,
    ⟨ref, bytes⟩, ⟨progress, external⟩, external, external, distinct, external,
    safe, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, external⟩, external, progress,
    ⟨progress, external⟩, ⟨ref, bytes⟩, trace, trace, timing, ⟨ref, bytes⟩, timing,
    external, ⟨rollback, external⟩, external, external⟩

theorem linux_equal : LinuxExpected := implements .linux
theorem windows_equal : WindowsExpected := implements .windows
theorem macos_equal : MacosExpected := implements .macos

end Quic.StreamAdvance.X86_64
