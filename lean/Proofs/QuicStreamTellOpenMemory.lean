import Proofs.QuicStreamTellReservation

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written submem subvalid)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
    {v w : Address} {count : Nat} {q : Request}

theorem Installed.writeState (bank : Installed p b m t slots) (g : Geometry p b)
    (dst : inside b.state v 8) (store : u = written t v w) :
    Installed p b (written m v w) u slots := by
  subst u
  refine ⟨?_,?_,bank.aligned⟩
  · intro x away
    simp only [written,HeapAlloc.Write.apply,bank.outside x away]
  · intro d val h
    refine (sameWord g.scratch (bank.aligned _ _ h).1 ?_).trans (bank.value _ _ h)
    intro x hx
    have miss : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) :=
      fun hit => (List.pairwise_cons.mp g.apart).1 _ (by simp)
        x (submem dst hit) (submem (Geometry.scratchStack _ _) hx)
    exact if_neg miss

def tagged (b : Buffers) (m : Bytes) (q : Request) (count : Nat) :=
  written (handleFields b m q count) (actionRecord b count + 32) q.tag

def opened (b : Buffers) (m : Bytes) (q : Request) (count : Nat) (f : Address) :=
  written (tagged b m q count) (b.stream+48) (f &&& ~~~2)

structure OpenFields (b : Buffers) (m : Bytes) (q : Request) (count : Nat) (f : Address) : Prop where
  record : inside b.list (actionRecord b count) 40
  aligned : (actionRecord b count).toNat % 8 = 0
  tag : wordAt m (b.stream+40) = q.tag
  flags : wordAt m (b.stream+48) = f

theorem ListReady.openFields (data : ListReady b m count 40) (g : Geometry p b)
    (xs : List Segment) :
    OpenFields b m (readRequest b m) count (flags (readState b m xs)) := by
  obtain ⟨dst,aligned⟩ := data.record g
  have installed := Installed.start p b m
  exact ⟨dst,aligned,installed.streamField g (d := 40) (by decide),installed.flagsWord g xs⟩

variable {f : Address}

theorem OpenFields.destination (fields : OpenFields b m q count f) (g : Geometry p b) :
    inside b.list (actionRecord b count+32) 8 ∧ (actionRecord b count+32).toNat % 8 = 0 :=
  recordField (d := 32) g fields.record fields.aligned (by decide) (by decide)

theorem OpenFields.initial (fields : OpenFields b m q count f) (g : Geometry p b)
    (bank : Installed p b (handleFields b m q count) t slots) (x : Address)
    (hit : b.state.Contains x) : t x.toNat = m x.toNat := by
  have miss := (List.pairwise_cons.mp g.apart).1 b.list (by simp) x hit
  have h16 := (recordField (d := 16) g fields.record fields.aligned (by decide) (by decide)).1
  have h24 := (recordField (d := 24) g fields.record fields.aligned (by decide) (by decide)).1
  rw [bank.state g x hit,handleFields,openedHandles]
  exact (writeListOutside h24 _ _ miss).trans
    ((writeListOutside h16 _ _ miss).trans (postedOutside _ miss))

theorem OpenFields.tagWord (fields : OpenFields b m q count f) (g : Geometry p b)
    (bank : Installed p b (handleFields b m q count) t slots) :
    wordAt t (b.stream+40) = q.tag :=
  (sameWord g.state (g.streamRead (d := 40) (by decide) (by decide))
    (fields.initial g bank)).trans fields.tag

theorem OpenFields.flagsWord (fields : OpenFields b m q count f) (g : Geometry p b)
    (bank : Installed p b (handleFields b m q count) t slots)
    (store : u = written t (actionRecord b count + 32) q.tag) :
    wordAt u (b.stream+48) = f := by
  subst u
  refine (sameWord g.state (g.streamRead (d := 48) (by decide) (by decide)) ?_).trans fields.flags
  intro x hit
  have miss := (List.pairwise_cons.mp g.apart).1 b.list (by simp) x hit
  exact (writeListOutside (fields.destination g).1 _ _ miss).trans (fields.initial g bank x hit)

end Quic.StreamTell.Registered
