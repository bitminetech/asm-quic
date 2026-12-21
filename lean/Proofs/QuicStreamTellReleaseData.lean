import Proofs.QuicStreamTellReleaseSpan
import Proofs.QuicStreamTellReleaseReady
import Proofs.QuicStreamTellHeapFacts

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc (Bytes Heap)
open Quic.StreamFree.Registered (Resources wordAt submem subvalid)
open Quic.StreamFree (Shape shape)
open Quic.StreamDropRx (view_read)

set_option maxHeartbeats 3000000

variable {p : Profile} {b : Buffers} {calls : Calls p} {deps : Dependencies p}
    {m t u initial : Bytes} {q : Request} {s : State} {tx : List Nat} {start : Nat}
    {top : Shape} {slots : List (Nat × Address)}

def releaseKey (p : Profile) (b : Buffers) (calls : Calls p) (deps : Dependencies p)
    (tx : List Nat) (xs : List Segment) (top : Shape) : StreamFree.Registered.Public :=
  ⟨releaseArgs p b calls deps,b.layout,tx,xs.map Segment.block,
    top.start,top.top,top.blocks,top.lists⟩

def releaseSlots (p : Profile) (b : Buffers) (slots : List (Nat × Address)) :=
  (sharedOffset p,BitVec.ofNat 64 b.layout.stream)::slots

theorem Installed.descriptor (bank : Installed p b m t (releaseSlots p b slots))
    (g : Geometry p b) :
    HeapAlloc.readLE t (cell p b (sharedOffset p)).toNat 8 = b.layout.stream := by
  have eq := congrArg BitVec.toNat (bank.value _ _ List.mem_cons_self)
  have bound : HeapAlloc.readLE t (cell p b (sharedOffset p)).toNat 8 < 2^64 :=
    StreamDropRx.readLE_bound _ _ _
  have small : b.layout.stream < 2^64 := by have := g.slot;have := g.extent;omega
  rw [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at eq
  exact eq

theorem ReleaseReady.resources (ok : ReleaseReady b initial m start q s tx top)
    (g : Geometry p b) (bank : Installed p b m t (releaseSlots p b slots))
    {d : StreamFree.Registered.Buffers} (args : d = releaseArgs p b calls deps) :
    ∃ data : Resources t d, StreamFree.Registered.publicKey data =
      releaseKey p b calls deps tx s.queue top := by
  subst d
  obtain ⟨h,own,rfl⟩ := ok.arena
  have same := bank.view g
  have edit : Edits b m t := fun i hi _ => same i hi
  have head := (view_read same (at_ := b.layout.stream+304) (width := 8)
    (by have := g.slot;omega)).trans own.input.receive.head
  have updated := own.edited g edit head
  exact ⟨⟨edit.heap g h own.slot,b.layout,tx,s.queue.map Segment.block,
    bank.descriptor g,updated.input⟩,rfl⟩

def retired (b : Buffers) (m u : Bytes) : Bytes :=
  fun i => if b.arena.toNat ≤ i ∧ i < b.arena.toNat+b.extent then u i else m i

theorem retiredView (b : Buffers) (m u : Bytes) :
    ∀ i < b.extent, localBytes b (retired b m u) i = localBytes b u i := by
  intro i hi
  exact if_pos (by omega)

theorem Installed.retired (bank : Installed p b m t slots) (g : Geometry p b)
    (protect : ∀ v : Address, StreamFree.Registered.untouched p (releaseArgs p b calls deps) v →
      u v.toNat = t v.toNat) :
    Installed p b (Registered.retired b m u) u slots := by
  refine ⟨?_,?_,bank.aligned⟩
  · intro v out
    simp only [Registered.retired]
    split
    · rfl
    · rename_i away
      exact (protect _ ⟨away,fun hit => out (submem (releaseWrite p b calls deps) hit)⟩).trans
        (bank.outside _ out)
  · intro d w hit
    have cell := (bank.aligned d w hit).1
    refine (sameWord (subvalid g.scratch cell) ⟨Nat.le_refl _,Nat.le_refl _⟩ ?_).trans (bank.value d w hit)
    intro v hv
    apply protect
    refine ⟨fun bad => (List.pairwise_cons.mp g.apart).1 _ (by simp) v bad
      (submem (Geometry.scratchStack p b) (submem cell hv)),?_⟩
    have start := hv.1
    change (Registered.cell p b d).toNat ≤ v.toNat at start
    rw [(bank.aligned d w hit).2.1] at start
    intro bad
    have lim := g.releaseLow calls deps
    have lt : v.toNat < ((releaseArgs p b calls deps).stackBase p).toNat +
      StreamFree.Registered.stackWritable p := bad.2
    omega

theorem PublishedList.retired (lst : PublishedList b initial m start q s) (g : Geometry p b)
    (u : Bytes) :
    PublishedList b initial (Registered.retired b m u) start q {s with freed := true} := by
  apply lst.advance (s' := {s with freed := true}) g _ rfl rfl
  intro v miss
  exact if_neg miss

end Quic.StreamTell.Registered
