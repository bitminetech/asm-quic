import Expected.QuicStreamFreeContract
import Proofs.QuicPut24Contract

namespace Quic.StreamFree.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (direct_target_after_slide)

variable {profile : Profile} {p : Buffers}

/-- All observed instructions execute in this function or a checked
    callee. No external operation occurs on any such trace. -/
theorem internal {es : List Event} (scope : ∀ e ∈ es, inScope profile p e) :
    allActions profile p es = [] := by
  unfold allActions
  apply List.filterMap_eq_nil_iff.mpr
  intro event member
  obtain ⟨r, hr, fits⟩ := (scope event member).1
  have matchPC : (p.images profile).any (fun r =>
      decide (r.base.toNat ≤ event.pc.toNat ∧ event.pc.toNat + event.width ≤ r.base.toNat + r.size)) := by
    exact List.any_eq_true.mpr ⟨r, hr, decide_eq_true fits⟩
  simp only [matchPC, if_pos]

theorem Geometry.offset_safe (g : Geometry profile p) (i : Nat) (hi : i < 8) :
    ∃ a : Address, a.toNat = p.offset.toNat + i ∧ untouched profile p a := by
  let a := BitVec.ofNat 64 (p.offset.toNat + i)
  have bound : p.offset.toNat + 8 ≤ 2 ^ 64 := g.offsetValid
  have atByte : a.toNat = p.offset.toNat + i := by
    unfold a
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have mem : p.offsetRegion.Contains a := by
    change p.offset.toNat ≤ a.toNat ∧ a.toNat < p.offset.toNat + 8
    omega
  refine ⟨a, atByte, fun bad => g.argumentsApart a bad mem, ?_⟩
  intro written
  apply g.offsetApart _ List.mem_cons_self a mem
  unfold Buffers.stackRead Region.Contains
  unfold Buffers.stackWrite Region.Contains at written
  dsimp only at *
  omega

variable {m : Model profile}

structure Completed (m : Model profile) (load : Load profile)
    (a : m.Initial) (es : List Event) (r : m.Final) : Prop where
  ran : m.run load a es r
  status : m.status r = StreamFree.status
  result : Outcome (m.input a).heap (m.input a).layout (m.input a).tx (m.input a).rx
    (stateBytes (m.after a r) (m.buffers a))
  geo : Geometry profile (m.buffers a)
  preserve : ∀ v : Address, untouched profile (m.buffers a) v →
    m.after a r v.toNat = m.before a v.toNat
  scope : ∀ e ∈ es, inScope profile (m.buffers a) e
  abi : m.abi load a r
  calls : m.callsValid load a es r
  bound : es.length ≤ 160 + 40 * (m.input a).layout.prior.length +
    2424 * ((m.input a).tx.length + (m.input a).rx.length)

/-- Each instantiation supplies existence, uniqueness through the first
    return, and trace equality under the documented public projection. -/
theorem implements
    (total : ∀ l a, m.entry l a → ∃ es r, Completed m l a es r)
    (unique : ∀ l a es r es' r', m.entry l a → Completed m l a es r →
      m.run l a es' r' → es = es' ∧ r = r')
    (publicTrace : ∀ l a es r l' a' es' r', m.entry l a → Completed m l a es r →
      m.entry l' a' → Completed m l' a' es' r' →
      publicKey (m.input a) = publicKey (m.input a') → es = es') :
    Equal (requirements m) := by
  have arbitrary : Executions m (Completed m) := by
    intro l a es r e run
    obtain ⟨es', r', cert⟩ := total l a e
    obtain ⟨rfl, rfl⟩ := unique l a _ _ _ _ e cert run
    exact cert
  have ref : referenceResult m := fun l a es r e run => (arbitrary l a es r e run).result
  have bytes : protectedBytes m := fun l a es r e run => (arbitrary l a es r e run).preserve
  have ret : Executions m (fun _ _ _ r => m.status r = StreamFree.status) :=
    fun l a es r e run => (arbitrary l a es r e run).status
  have offset : Executions m (fun _ a _ r => ∀ i < 8,
      m.after a r ((m.buffers a).offset.toNat + i) = m.before a ((m.buffers a).offset.toNat + i)) := by
    intro l a es r e run i hi
    obtain ⟨v, eq, ok⟩ := (arbitrary l a es r e run).geo.offset_safe i hi
    rw [← eq]
    exact bytes l a es r e run v ok
  have trace : sameObservation m id := fun l a es r l' a' es' r' e run e' run' key =>
    publicTrace l a es r l' a' es' r' e (arbitrary l a es r e run)
      e' (arbitrary l' a' es' r' e' run') key
  have footprint : protectedBytes m ∧ Executions m (fun _ a es _ =>
      Geometry profile (m.buffers a) ∧ ∀ e ∈ es, inScope profile (m.buffers a) e) :=
    ⟨bytes, fun l a es r e run => ⟨(arbitrary l a es r e run).geo, (arbitrary l a es r e run).scope⟩⟩
  have progress : (∀ l a, m.entry l a → ∃ es r, m.run l a es r) ∧
      Executions m (fun _ a es _ => es.length ≤ 160 + 40 * (m.input a).layout.prior.length +
        2424 * ((m.input a).tx.length + (m.input a).rx.length)) := by
    refine ⟨?_, fun l a es r e run => (arbitrary l a es r e run).bound⟩
    intro l a e
    obtain ⟨es, r, ran⟩ := total l a e
    exact ⟨es, r, ran.ran⟩
  have rollback : Executions m (fun _ a _ r => m.status r ≠ StreamFree.status → stateUnchanged m a r) :=
    fun l a es r e run fail => False.elim (fail (ret l a es r e run))
  have safe : Executions m m.callsValid := fun l a es r e run => (arbitrary l a es r e run).calls
  have abi : Executions m (fun l a _ r => m.abi l a r) :=
    fun l a es r e run => (arbitrary l a es r e run).abi
  have timing : ∀ (cost : Event → Nat) (retire : Nat), sameObservation m
      (fun es => es.length * retire + (es.map cost).sum) := by
    intro cost retire l a es r l' a' es' r' e run e' run' key
    have same : es = es' := trace l a es r l' a' es' r' e run e' run' key
    rw [same]
  have external : Executions m (fun _ a es _ => allActions profile (m.buffers a) es = []) :=
    fun l a es r e run => internal (arbitrary l a es r e run).scope
  have distinct : Executions m (fun _ a _ _ => ((m.input a).tx ++ (m.input a).rx).Nodup) :=
    fun _ a _ _ _ _ => (m.input a).input.separate
  exact ⟨ret, ref, ref, offset, rollback, ref, footprint,
    ⟨ref, bytes⟩, ⟨progress, external⟩, external, external, distinct, external,
    safe, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, external⟩, external, progress,
    ⟨progress, external⟩, ⟨ref, bytes⟩, trace, trace, timing, ⟨ref, bytes⟩, timing,
    external, ⟨rollback, external⟩, external, external⟩

end Quic.StreamFree.Registered
