import Proofs.QuicStreamTellFront

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (written wordAt subvalid submem)
open Quic.HeapAlloc.Registered (offset_nat)
set_option maxHeartbeats 1200000

variable {b : Buffers} {p : Profile} {m t : Bytes} {s : State} {q : Request} {x : Segment}

theorem Front.preserve (src : Front b m s) (g : Geometry p b)
    (same : ∀ i, b.layout.stream+304 ≤ i → i < b.extent → localBytes b t i = localBytes b m i) :
    Front b t s := by
  have room := g.slot.2
  refine ⟨?_,?_,src.span,?_⟩
  · exact (StreamDropRx.readLE_agree (base := b.layout.stream+304) (width := 8)
      (other := b.layout.stream+304) (fun i hi => same _ (by omega) (by omega))).trans src.head
  · rw [← src.cursor,read64At,read64At]
    apply congrArg (BitVec.ofNat 64)
    apply StreamDropRx.readLE_agree
    intro i hi
    exact same _ (by omega) (by omega)
  · intro x hx
    have base := (src.span _ hx).afterSlot
    have top := (src.span _ hx).fits
    obtain ⟨off,sz,run⟩ := src.segments x hx
    refine ⟨?_,?_,run.keep (fun i lo hi => same _ (by omega) (by omega))⟩
    · rw [← off]
      apply StreamDropRx.readLE_agree
      intro i hi
      exact same _ (by omega) (by omega)
    · rw [← sz]
      apply StreamDropRx.readLE_agree
      intro i hi
      exact same _ (by omega) (by omega)

theorem Emission.state {count n : Nat} (em : Emission b m t count n)
    (g : Geometry p b) (x : Address) (hit : b.state.Contains x) : t x.toNat = m x.toNat := by
  have miss := (List.pairwise_cons.mp g.apart).1 b.list (by simp) x hit
  have enough := em.enough
  simp only [Region.Contains,Buffers.list] at miss
  exact em.outside _ (by omega) (by omega)

theorem Front.opened (src : Front b m s) (g : Geometry p b) (data : ListReady b m s.count 40)
    (q : Request) :
    Front b (Registered.opened b m q s.count (flags s)) (afterOpen q s) := by
  suffices res : Front b (Registered.opened b m q s.count (flags s)) s from
    ⟨res.head,res.cursor,res.span,res.segments⟩
  apply src.preserve g
  intro i lo hi
  have pos : (b.arena + BitVec.ofNat 64 i).toNat = b.arena.toNat+i :=
    offset_nat g.state (w := 1) hi (by decide)
  have hit : b.state.Contains (b.arena + BitVec.ofNat 64 i) := by
    simp only [Region.Contains,Buffers.state,pos];omega
  have eq := (data.taggedFrame g q).state g _ hit
  rw [pos] at eq
  have addr : (b.stream+48).toNat = b.stream.toNat+48 :=
    offset_nat (subvalid g.state g.streamInside) (d := 48) (w := 8) (by dsimp;decide) (by decide)
  rw [g.stream_nat] at addr
  unfold localBytes Registered.opened
  refine Eq.trans ?_ eq
  have miss : ¬ ((b.stream+48).toNat ≤ b.arena.toNat+i ∧
      b.arena.toNat+i < (b.stream+48).toNat+8) := by omega
  exact if_neg miss

theorem BlockSpan.nonzero (a : BlockSpan b x) (g : Geometry p b) : BitVec.ofNat 64 x.block ≠ 0 := by
  have before := a.afterSlot
  have fit := a.fits
  have extent := g.extent
  intro h
  have n := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at n
  change x.block = 0 at n
  omega

theorem Front.offsetEq (src : Front b m s) (hx : x ∈ s.queue) :
    BitVec.ofNat 64 x.offset = s.credit.stream.consumed ↔ x.offset = s.credit.stream.consumed.toNat := by
  have bound : x.offset < 2^64 := by
    rw [← (src.segments _ hx).offset]
    exact StreamDropRx.readLE_bound _ _ _
  constructor
  · intro h
    rw [← h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  · intro h
    simp [h]

end Quic.StreamTell.Registered
