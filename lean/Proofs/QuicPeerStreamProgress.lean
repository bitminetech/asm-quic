import Proofs.QuicPeerStreamDirectory
import Proofs.QuicStreamFindReference

namespace Quic.PeerStream

open Quic.HeapAlloc
open Quic.StreamDropRx (write_other)

variable {l : Layout} {m : Bytes} {xs : List Nat} {n i k bit later : Nat}

/-- The event that terminates the opening loop. The successful case names
    the newly linked head. A failed attempt leaves no free slot. -/
inductive Stop (l : Layout) (k later : Nat) (out : Outcome) (added : List Nat) : Prop
  | full (count : added.length ≤ later) (error : out.error = 1)
      (offset : out.offset = 0) (full : ¬ StreamNew.enough l out.arena) :
      Stop l k later out added
  | complete (count : added.length = later + 1) (error : out.error = 0)
      (front : ∃ i rest, added = i :: rest ∧ out.offset = l.base.slot i) :
      Stop l k later out added

structure Progress (l : Layout) (n : Nat) (xs : List Nat) (k later : Nat)
    (out : Outcome) (added : List Nat) : Prop where
  directory : Directory l n out.arena (added ++ xs)
  count : readLE out.arena (l.base.conn + 2160) 8 = k + added.length
  terminal : Stop l k later out added

theorem Stop.prepend {out : Outcome} {added : List Nat}
    (h : Stop l (k+1) later out added) (i : Nat) :
    Stop l k (later+1) out (added ++ [i]) := by
  cases h with
  | full len err off full =>
    exact .full (by simp [len]) err off full
  | complete len err front =>
    obtain ⟨j, rest, rfl, off⟩ := front
    refine .complete ?_ err ⟨j,rest ++ [i],rfl,off⟩
    simp only [List.length_cons] at len
    simp [show rest.length = later by omega]

theorem Progress.prepend {out : Outcome} {added : List Nat}
    (h : Progress l n (i :: xs) (k+1) later out added) :
    Progress l n xs k (later+1) out (added ++ [i]) := by
  refine ⟨by simpa using h.directory, ?_, h.terminal.prepend i⟩
  rw [h.count, List.length_append, List.length_singleton]
  omega

theorem progress (d : Directory l n m xs) (b : bit < 2) (ok : k + later < 2^60)
    (count : readLE m (l.base.conn + 2160) 8 = k) :
    ∃ added, Progress l n xs k later (openThrough l bit m k later) added := by
  induction later generalizing k m xs with
  | zero =>
    rw [openThrough]
    cases pick : StreamNew.selected l m with
    | none =>
      exact ⟨[], d, count, .full (by decide) rfl rfl (StreamNew.exhausted.mp pick)⟩
    | some off =>
      obtain ⟨i, rfl, _⟩ := StreamNew.first pick
      simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide)]
      exact ⟨[i], d.insert b ok pick, count_after l m bit i ok,
        .complete rfl rfl ⟨i,[],rfl,rfl⟩⟩
  | succ later ih =>
    rw [openThrough]
    cases pick : StreamNew.selected l m with
    | none =>
      exact ⟨[], d, count, .full (Nat.zero_le _) rfl rfl (StreamNew.exhausted.mp pick)⟩
    | some off =>
      obtain ⟨i, rfl, _⟩ := StreamNew.first pick
      simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide)]
      have bound : k < 2^60 := by omega
      obtain ⟨added,h⟩ := ih (d.insert b bound pick) (by omega) (count_after l m bit i bound)
      exact ⟨_, h.prepend⟩

def table (l : Layout) (m : Bytes) : StreamFind.Table where
  id j := BitVec.ofNat 64 (readLE m (l.base.slot j.toNat + 32) 8)
  next j := BitVec.ofNat 64 (readLE m (l.base.next j.toNat) 8)

theorem frontValue {p : Nat} (links : StreamFree.Links l.base m p xs) :
    BitVec.ofNat 64 (readLE m p 8) = StreamFind.head (slots l m xs) := by
  rw [links.front_eq]
  cases xs <;> rfl

theorem lookupChain {p : Nat} (links : StreamFree.Links l.base m p xs) (limit : l.count ≤ 1048576)
    (distinct : xs.Nodup) :
    StreamFind.Links (table l m) l.count (slots l m xs) ∧
    ((slots l m xs).map StreamFind.Slot.index).Nodup := by
  induction links with
  | nil => exact ⟨.empty, List.nodup_nil⟩
  | @cons _ j tail _ bound _ _ rest ih =>
    change j < l.count at bound
    have small : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨chain, unique⟩ := ih distinct
    simp only [slots, List.map_cons]
    refine ⟨.cons ?_ ?_ ?_ ?_ chain, List.nodup_cons.mpr ⟨?_, unique⟩⟩
    · exact small.symm ▸ bound
    · intro eq
      have := congrArg BitVec.toNat eq
      change (BitVec.ofNat 64 j).toNat = 18446744073709551615 at this
      omega
    · simp only [table, small]
    · simpa only [table, small] using frontValue rest
    · intro member
      obtain ⟨s,hs,eq⟩ := List.mem_map.mp member
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
      obtain ⟨ys,zs,rfl⟩ := List.append_of_mem hv
      have hv' : v < l.count := rest.locate.2.1
      change BitVec.ofNat 64 v = BitVec.ofNat 64 j at eq
      have ev := congrArg BitVec.toNat eq
      rw [small, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ev
      exact fresh (by simp [ev])

theorem Directory.valid (d : Directory l n m xs) :
    StreamFind.Valid (table l m) l.count (slots l m xs) := by
  obtain ⟨h,u⟩ := lookupChain d.chain d.bounds.streamBound d.distinct
  exact ⟨h,u,StreamFind.length_bound_of_acyclic h u,d.bounds.streamBound⟩

theorem lengthBound (d : Directory l n m xs) : xs.length ≤ l.count := by
  simpa [slots] using d.valid.lengthBound

theorem Progress.capacity {out : Outcome} {added : List Nat}
    (h : Progress l n xs k later out added) : added.length + xs.length ≤ l.count := by
  simpa using lengthBound h.directory

end Quic.PeerStream
