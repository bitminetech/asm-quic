import Proofs.QuicConnFreeNested
import Proofs.QuicConnFreeRefinement
import Proofs.QuicStreamFreeRefinement

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

variable {m u v : Bytes} {n p i : Nat} {h : Heap m n} {k : Heap u n} {g : Heap v n}
  {xs ys : List Nat}


open Quic.StreamDropRx (view_read viewHeap)
open Quic.StreamFree (shape)

variable {l : Layout} {ss : List Member} {s : Member}

theorem child_input (input : StreamFree.Input (focus l s ss) h s.tx s.rx)
    (view : ∀ i < n, u i = m i) :
    StreamFree.Input (focus l s ss) (viewHeap h view) s.tx s.rx := by
  have d := input.directory
  have b := d.bounds
  have a := d.slot
  have high : h.start ≤ n := by have := h.containsHeap; omega
  have root := b.root_fit
  have lim := b.extent
  have base := h.containsHeap.1
  unfold fixedBytes at base
  refine ⟨⟨b, ⟨?_, ?_, ?_, ?_, ?_⟩, d.unique, d.links.rebase ?_ ?_⟩,
    StreamDrop.viewChain view a input.send, StreamDropRx.viewChain view a input.receive,
    input.separate⟩
  · exact (view_read view (at_ := 912) (width := 8) (by omega)).trans d.header.connTable
  · exact (view_read view (at_ := 920) (width := 8) (by omega)).trans d.header.connCount
  · exact (view_read view (at_ := 928) (width := 8) (by omega)).trans d.header.streamTable
  · exact (view_read view (at_ := 936) (width := 8) (by omega)).trans d.header.streamCount
  · exact (view_read view (at_ := (focus l s ss).conn + 4) (width := 4)
      (by unfold StreamFree.Layout.root at root; omega)).trans d.header.live
  · exact (view_read view (at_ := (focus l s ss).root) (width := 8) (by omega)).trans d.links.front_eq
  · intro j hj
    have := b.slot_fit (d.links.valid hj)
    exact ⟨view_read view (by omega), view_read view (by omega),
      view_read view (by unfold StreamFree.Layout.next; omega)⟩

namespace Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event inside)

def embed : StreamFree.Registered.Part → Part
  | .wrapper => .stream
  | .heap => .heap
  | .conn => .conn
  | .index => .index
  | .slot => .slot

variable {profile : Profile} {p : Buffers} {q : StreamFree.Registered.Buffers}

structure Includes (profile : Profile) (p : Buffers) (q : StreamFree.Registered.Buffers) : Prop where
  state : q.stateRegion = p.stateRegion
  region : ∀ j : StreamFree.Registered.Part, j.region profile q = (embed j).region profile p
  arg : inside (p.stackRead profile) q.offset 8
  stackRead : inside (p.stackRead profile) (q.stackBase profile)
    (StreamFree.Registered.stackWritable profile + profile.stack)
  stackWrite : inside (p.stackWrite profile) (q.stackBase profile)
    (StreamFree.Registered.stackWritable profile)

theorem Includes.scope (a : Includes profile p q) {es : List Event}
    (child : ∀ e ∈ es, StreamFree.Registered.inScope profile q e) :
    ∀ e ∈ es, inScope profile p e := by
  intro e mem
  obtain ⟨⟨r, region, hit⟩, data⟩ := child e mem
  refine ⟨⟨r, ?_, hit⟩, ?_⟩
  · simp only [StreamFree.Registered.Buffers.images, List.mem_cons, List.not_mem_nil,
      or_false] at region
    have member (j : StreamFree.Registered.Part) : j.region profile q ∈ p.images profile := by
      rw [a.region]
      exact Part.member _ _ _
    rcases region with rfl | rfl | rfl | rfl | rfl
    · exact member .wrapper
    · exact member .heap
    · exact member .conn
    · exact member .index
    · exact member .slot
  · rintro ⟨op, loc, count⟩ present
    have ok := data _ present
    cases op
    · rcases ok with arg | off | stack
      · exact .inl (a.state ▸ arg)
      · exact .inr (.inr (subinside a.arg off))
      · exact .inr (.inr (subinside a.stackRead stack))
    · rcases ok with arg | stack
      · exact .inl (a.state ▸ arg)
      · exact .inr (subinside a.stackWrite stack)

end Registered

end Quic.ConnFree
