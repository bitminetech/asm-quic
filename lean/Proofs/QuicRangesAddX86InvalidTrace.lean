import Proofs.QuicRangesAddX86Run
import Proofs.QuicRangesAddX86Data

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs)

attribute [local irreducible] memoryBytes

def InvalidPublic (mem : ByteMemory) (l : Layout) : Prop :=
  let req := requestAt mem l.request.toNat
  ¬ RangesRemove.supportedCapacity req.capacity ∨
    req.capacity < RangesRemove.count mem l.list.toNat ∨ req.incoming.stop < req.incoming.start

/-- The exact invalid trace reads only the original header, request words and stack return. -/
theorem invalid_trace_data (os : OS) (l : Layout) (mem : ByteMemory) (capacity : Val) (count : Nat)
    (loans : Loans os.profile image mem l) :
    ∀ o ∈ invalidTrace l.code l.list l.request l.stack capacity count, ∀ e ∈ o.data,
      DataAccess os l mem e := by
  intro o entry e data
  unfold invalidTrace at entry
  rcases List.mem_append.mp entry with early | returned
  · rcases List.mem_append.mp early with cap | validation
    · unfold capacityTrace at cap
      split at cap
      · simp [siteObservation] at cap
        rcases cap with h | h | h <;> subst o <;> simp at data
        subst e
        exact read_request os l mem 16 loans.request (by decide)
      · simp [siteObservation] at cap
        rcases cap with h | h | h | h | h <;> subst o <;> simp at data
        subst e
        exact read_request os l mem 16 loans.request (by decide)
    · split at validation
      · unfold validationTrace at validation
        split at validation
        · simp [siteObservation] at validation
          rcases validation with h | h | h <;> subst o <;> simp at data
          subst e
          exact read_header os l mem loans.list
        · simp [siteObservation] at validation
          rcases validation with h | h | h | h | h | h | h <;>
            subst o <;> simp at data <;> subst e
          · exact read_header os l mem loans.list
          · exact read_request os l mem 8 loans.request (by decide)
          · simpa using read_request os l mem 0 loans.request (by decide)
      · simp at validation
  · simp [returnTrace, siteObservation] at returned
    rcases returned with h | h <;> subst o <;> simp at data
    subst e
    exact read_stack os l mem loans.stack

theorem invalid_prefix_data (os : OS) (load : Load os.profile) (s t : Cpu) (trace : List Obs)
    (entered : Entered (registered os) load s) (invalid : InvalidPublic (memoryBytes s.mem) (layout load s))
    (run : Runs (registered os) load s trace t) :
    ∀ o ∈ trace, ∀ e ∈ o.data, DataAccess os (layout load s) (memoryBytes s.mem) e := by
  obtain ⟨finish, all, executed, _, shape, done, _, _, _⟩ := registered_invalid os load s entered invalid
  obtain ⟨tail, eq, _⟩ :=
    prefix_of_complete (step := (registered os).step load s) (done := (registered os).complete load s)
      transition_deterministic (registered_terminal os load s) executed done run
  rw [eq] at shape
  intro o observed
  have seen : o ∈ invalidTrace (layout load s).code (layout load s).list (layout load s).request
      (layout load s).stack (BitVec.ofNat 64 ((requestAt (memoryBytes s.mem) (layout load s).request.toNat).capacity))
      (RangesRemove.count (memoryBytes s.mem) (layout load s).list.toNat) := by
    rw [← shape]
    exact List.mem_append_left tail observed
  exact invalid_trace_data os _ _ _ _ entered.2 o seen

theorem invalid_complete_trace (os : OS) (load : Load os.profile) (s t : Cpu) (trace : List Obs)
    (entered : Entered (registered os) load s) (invalid : InvalidPublic (memoryBytes s.mem) (layout load s))
    (run : Runs (registered os) load s trace t) (done : (registered os).complete load s t) :
    let l := layout load s
    let m := memoryBytes s.mem
    trace = invalidTrace l.code l.list l.request l.stack
      (BitVec.ofNat 64 (requestAt m l.request.toNat).capacity) (RangesRemove.count m l.list.toNat) := by
  obtain ⟨finish, all, executed, _, shape, completed, _, _, _⟩ := registered_invalid os load s entered invalid
  have eq :=
    (complete_unique (step := (registered os).step load s) (done := (registered os).complete load s)
      transition_deterministic (registered_terminal os load s) run done executed completed).1
  exact eq.trans shape

/-- Invalid requests have the same entire architectural trace under public input equivalence. -/
theorem invalid_paired_trace (os : OS) :
    Paired (registered os) fun load s a _ _ b _ =>
      InvalidPublic (memoryBytes s.mem) (layout load s) → a = b := by
  intro load other s d a b t u input input' same key run run' done done' invalid
  change layout load s = layout other d at same
  change PublicInputs (memoryBytes s.mem) (memoryBytes d.mem) (layout load s) at key
  have bad : InvalidPublic (memoryBytes d.mem) (layout other d) := by
    rw [← same]
    unfold InvalidPublic
    rw [key.1, ← key.2.1]
    exact invalid
  have p := invalid_complete_trace os load s t a input invalid run done
  have q := invalid_complete_trace os other d u b input' bad run' done'
  dsimp only at p q
  rw [p, q, ← same, key.1, key.2.1]

end Quic.RangesAdd.X86_64
