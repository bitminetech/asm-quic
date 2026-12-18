import Proofs.QuicPeerStreamValid
import Proofs.QuicPeerStreamVacancies

namespace Quic.PeerStream.Registered

open Quic.HeapAlloc

variable {b c : Buffers} {x y : Bytes} {r : Resources b x} {q : Resources c y}

/-- The wrappers can borrow exactly one in-bounds slot when lookup succeeds.
    The exhaustion case never yields the last partially opened stream. -/
theorem resolvedSlot (r : Resources b x) (nz : (expected r).offset ≠ 0) :
    ∃ i < r.layout.count, (expected r).offset = r.layout.base.slot i ∧
      (expected r).error = 0 := by
  rw [referenceSplit] at nz ⊢
  by_cases h : 2 ≤ r.id.val % 4
  · rw [if_pos h] at nz
    exact False.elim (nz rfl)
  rw [if_neg h] at nz ⊢
  cases eq : found r with
  | some slot =>
    obtain ⟨pre,post,h,_⟩ := (StreamFind.first_hit _ (lookupSlots r) slot).mp eq
    have mem : slot ∈ lookupSlots r := by rw [h]; simp
    exact ⟨_,StreamFind.linked_indices r.input.directory.valid.linked mem,rfl,rfl⟩
  | none =>
    simp only [eq,missingResult,localResult,peerResult,peerRun] at nz ⊢
    by_cases a : initiator r = param r 16
    · rw [if_pos a] at nz
      exact False.elim (nz rfl)
    rw [if_neg a] at nz ⊢
    by_cases d : param r 2168 ≤ ordinal r
    · rw [if_pos d] at nz
      exact False.elim (nz rfl)
    rw [if_neg d] at nz ⊢
    by_cases start : ordinal r < param r 2160
    · rw [if_pos start] at nz
      exact False.elim (nz rfl)
    · rw [if_neg start] at nz ⊢
      obtain ⟨added,h⟩ := progress r.input.directory (initiatorBound r)
        (k := param r 2160) (later := ordinal r - param r 2160)
        (by have := ordinalBound r; omega) rfl
      cases h.terminal with
      | full _ _ z _ => exact False.elim (nz z)
      | complete _ e front =>
        obtain ⟨i,rest,rfl,off⟩ := front
        cases h.directory.chain with
        | cons _ valid _ _ _ => exact ⟨i,valid,off,e⟩

def Plan.offset (l : Layout) : Plan → Nat
  | .exhausted => 0
  | .last off => l.base.slot (off / StreamAt.stride)
  | .more _ rest => rest.offset l

theorem plannedOffset (l : Layout) (bit : Nat) (m : Bytes) (k later : Nat) :
    (openThrough l bit m k later).offset = (plan l bit m k later).offset l := by
  induction later generalizing k m with
  | zero =>
    rw [openThrough, plan]
    cases StreamNew.selected l m <;> rfl
  | succ later ih =>
    rw [openThrough, plan]
    cases StreamNew.selected l m with
    | none => rfl
    | some off => exact ih _ _

theorem Public.offset (pub : Public r q) : (expected r).offset = (expected q).offset := by
  have ord : ordinal r = ordinal q := by unfold ordinal; rw [pub.query]
  have bit : initiator r = initiator q := by unfold initiator; rw [pub.query]
  have peer : (peerRun r).offset = (peerRun q).offset := by
    have same := pub.param_eq 2160 (by decide)
    unfold peerRun
    by_cases h : ordinal r < param r 2160
    · rw [if_pos h, ← same, ← ord, if_pos h]
    · rw [if_neg h, ← same, ← ord, if_neg h]
      rw [plannedOffset,plannedOffset]
      have p := pub.attempts_eq (Nat.le_of_not_lt h)
      unfold attempts at p
      rw [p,pub.layout,same,ord]
  rw [referenceSplit,referenceSplit,show r.id.val % 4 = q.id.val % 4 by rw [pub.query],pub.found_eq]
  split
  · rfl
  cases found q with
  | some slot => simp only [pub.layout]
  | none =>
    simp only [missingResult,bit,pub.param_eq 16 (by decide)]
    split
    · rfl
    simp only [peerResult,ord,pub.param_eq 2168 (by decide)]
    split
    · rfl
    exact peer

end Quic.PeerStream.Registered
