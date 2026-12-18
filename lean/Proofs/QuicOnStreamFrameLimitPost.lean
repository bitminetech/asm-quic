import Proofs.QuicOnStreamFrameLimitStores

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem subvalid)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.RxLimits (address)
open Quic.PeerStream.Registered (Agree)

set_option maxHeartbeats 2000000
variable {p : Profile} {b : Buffers} {m mem n : Bytes} {v w : Address}

theorem writeAgree {model : Bytes} {k : Nat}
    (same : Agree b.extent (view mem b.state) model)
    (pos : v.toNat = b.state.toNat + k) (value : Address) :
    Agree b.extent (view (written mem v value) b.state)
      ((Write.mk k 8 value.toNat).apply model) := by
  apply PeerStream.Registered.Agree.trans _ (same.write _)
  intro i _
  simp only [written,view,Write.apply,pos,Nat.add_assoc,
    Nat.add_le_add_iff_left,Nat.add_lt_add_iff_left,Nat.add_sub_add_left]

theorem answerAgree (g : Geometry p b) (mem : Bytes) (w : Address) :
    Agree b.extent (view (written mem b.output w) b.state) (view mem b.state) := by
  apply View.agree _ g
  intro x hx
  unfold written Write.apply
  dsimp only
  rw [if_neg]
  intro overlap
  have hit := submem g.answerWords.1 (x := x) overlap
  rcases hx with a|a
  · exact g.eventApart (by simp) x a hit
  · exact g.stateApart (by simp) x a hit

variable (r : Resources b m)

def afterLimits :=
  if (creditResult r).decision = .accepted then credited (resolved r) (conn r) r.size
  else (resolved r).arena

def creditError := (creditResult r).decision.transportError

structure CheckedLimits (mem : Bytes) : Prop where
  arena : Agree b.extent (view mem b.state) (afterLimits r)
  code : wordAt mem b.output = creditError r
  offset : wordAt mem (b.output+8) = selected r

variable (g : Geometry p b) (nz : (resolved r).offset ≠ 0)
include g nz

theorem slotPos (d : Nat) (hd : d + 8 ≤ 352) :
    (address (pointer r) d).toNat = b.state.toNat + ((resolved r).offset + d) := by
  have := (selected_bounds r nz).1
  unfold address pointer selected
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact offset_nat g.state (d := (resolved r).offset+d) (w := 8)
    (by change _ ≤ b.extent; omega) (by decide)

theorem connPos (d : Nat) (hd : d + 8 ≤ 2520) :
    (address (connection r) d).toNat = b.state.toNat + (conn r + d) := by
  have := (selected_bounds r nz).1
  have := (connectionBounds r nz).1
  unfold address connection
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact offset_nat g.state (d := conn r+d) (w := 8)
    (by change _ ≤ b.extent; omega) (by decide)

theorem creditAgree (same : Agree b.extent (view mem b.state) (resolved r).arena) :
    Agree b.extent (view (creditStores r mem) b.state) (credited (resolved r) (conn r) r.size) := by
  let q := (creditResult r).state
  have seen := writeAgree (b := b) same (slotPos r g nz 320 (by decide)) q.streamSeen
  have charged := writeAgree (b := b) seen (connPos r g nz 2136 (by decide)) q.connectionSeen
  unfold creditStores credited
  dsimp only
  split
  · exact writeAgree (b := b) charged (slotPos r g nz 328 (by decide)) q.streamFinal
  · exact charged

theorem storesAway {region : Region} (apart : b.arena.Disjoint region) (ok : inside region v 8) :
    wordAt (creditStores r mem) v = wordAt mem v := by
  have a := (streamCell r g nz 320 (by decide)).hit
  have c := (ownerCell r g nz 2136 (by decide)).hit
  have f := (streamCell r g nz 328 (by decide)).hit
  unfold creditStores
  dsimp only
  split
  · exact (arena_preserves f apart ok _ _).trans
      ((arena_preserves c apart ok _ _).trans (arena_preserves a apart ok _ _))
  · exact (arena_preserves c apart ok _ _).trans (arena_preserves a apart ok _ _)

theorem checkLimits (same : Agree b.extent (view mem b.state) (resolved r).arena)
    (slot : wordAt mem (b.output+8) = selected r)
    (eff : n = limitBytes (limitKey r p) mem) :
    CheckedLimits r n := by
  rw [eff,limitBytes_eq r g nz same]
  refine ⟨(answerAgree g _ _).trans ?_,wordWritten _ _ _,?_⟩
  · unfold afterLimits
    split
    · exact creditAgree r g nz same
    · exact same
  · rw [wordPreserved _ _ _ _ (.inl (by rw [g.answerWords.2.2.1]; exact Nat.le_refl _))]
    split
    · exact (storesAway r g nz (g.stateApart (by simp)) g.answerWords.2.1).trans slot
    · exact slot

theorem limitKeeps (same : Agree b.extent (view mem b.state) (resolved r).arena)
    (eff : n = limitBytes (limitKey r p) mem) (v : Address) (away : untouched p b v) :
    n v.toNat = mem v.toNat := by
  have keep {x : Address} {reg : Region} (ok : inside reg x 8) (a : ¬ reg.Contains v)
      (q : Bytes) (w : Address) : written q x w v.toNat = q v.toNat := by
    unfold written Write.apply
    dsimp only
    exact if_neg (fun h => a (submem ok h))
  rw [eff,limitBytes_eq r g nz same,keep g.answerWords.1 away.1]
  split
  · unfold creditStores
    split
    · exact (keep (streamCell r g nz 328 (by decide)).hit away.2.1 _ _).trans
        ((keep (ownerCell r g nz 2136 (by decide)).hit away.2.1 _ _).trans
          (keep (streamCell r g nz 320 (by decide)).hit away.2.1 _ _))
    · exact (keep (ownerCell r g nz 2136 (by decide)).hit away.2.1 _ _).trans
        (keep (streamCell r g nz 320 (by decide)).hit away.2.1 _ _)
  · rfl

theorem limitSaved (same : Agree b.extent (view mem b.state) (resolved r).arena)
    (eff : n = limitBytes (limitKey r p) mem) (ok : inside (b.stack p) v 8) :
    wordAt n v = wordAt mem v := by
  have outside : b.output.toNat + 8 ≤ v.toNat ∨ v.toNat + 8 ≤ b.output.toNat := by
    by_cases lower : b.output.toNat ≤ v.toNat
    · left
      apply Nat.le_of_not_lt
      intro hit
      exact g.answerApart (by simp) v (submem g.answerWords.1 ⟨lower,hit⟩)
        (submem ok ⟨Nat.le_refl _,by change v.toNat < v.toNat + 8; omega⟩)
    · right
      apply Nat.le_of_not_lt
      intro hit
      exact g.answerApart (by simp) b.output
        (submem g.answerWords.1 ⟨Nat.le_refl _,by change b.output.toNat < b.output.toNat+8; omega⟩)
        (submem ok ⟨by change v.toNat ≤ b.output.toNat; omega,hit⟩)
  rw [eff,limitBytes_eq r g nz same,wordPreserved _ _ _ _ outside]
  split
  · exact storesAway r g nz (g.stateApart (by simp)) ok
  · rfl

end Quic.OnStreamFrame.Registered
