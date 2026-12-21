import Proofs.QuicFrameAckPairData

namespace Quic.FrameAck.Registered.PairCall

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.TPRead.Registered (readsImage)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (submem)
open Quic.Vget (relativeAddress)

structure Block (p : Profile) (b : Buffers) (exec : Address → Prop) (rd : Address → BitVec 8)
    (atPC : Address) (code : List UInt8) : Prop where
  valid : (Region.mk atPC code.length).Valid
  fixed : ∀ v, (Region.mk atPC code.length).Contains v → untouched p b v
  image : readsImage rd atPC code
  fetch : ∀ i < code.length, exec (relativeAddress atPC i)

structure Images {p : Profile} (l : Load p) (b : Buffers) (exec : Address → Prop)
    (rd : Address → BitVec 8) (body decoder : List UInt8) : Prop where
  slide : NoWrap l
  pair : Block p b exec rd (b.child .pair) body
  single : Block p b exec rd (b.child .single) decoder
  edges : ∀ e ∈ (V2.Linked.sites p).incoming ++ (V2.Linked.sites p).nested,
    Block p b exec rd (e.site + l.slide - BitVec.ofNat 64 e.setup.length)
      (e.setup ++ e.bytes ++ e.resumeBytes)

variable {p : Profile} {l : Load p} {b : Buffers} {calls : Calls p}
  {exec : Address → Prop} {rd read : Address → BitVec 8} {pc : Address}
  {body decoder code : List UInt8}

theorem Block.stable (d : Block p b exec rd pc code)
    (eq : ∀ v, untouched p b v → read v = rd v) : readsImage read pc code := by
  intro i hi
  have hit := offset_in d.valid (a := pc) (w := code.length) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
  exact (eq _ (d.fixed _ hit)).trans (d.image i hi)

theorem Block.stackSep (d : Block p b exec rd pc code) (g : Geometry p b) :
    (Region.mk pc code.length).Disjoint (stack p b) :=
  fun v h x => d.fixed v h _ (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))) (submem (stackHit g) x)

theorem Block.outSep (d : Block p b exec rd pc code) (g : Geometry p b) :
    (Region.mk pc code.length).Disjoint (output p b) :=
  fun v h x => d.fixed v h (b.scratch p) (by simp) (submem (outputHit g) x)

theorem Images.loaded (d : Images l b exec rd body decoder)
    (g : Geometry p b) (loc : Located l calls b) (bind : Resolved l calls)
    (eq : ∀ v, untouched p b v → read v = rd v) :
    V2.Linked.loaded (calls (site p)) read exec (stack p b) (output p b) body decoder := by
  refine ⟨placement bind d.slide,?_⟩
  have pair : (calls (site p)).actualEntry = b.child .pair := (Call.extra.target loc).symm
  rw [pair,leaf loc bind,(bind (site p)).2.2]
  intro block mem
  have h : Block p b exec rd block.1 block.2 := by
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at mem
    rcases mem with (rfl|rfl)|⟨e,he,rfl⟩
    · exact d.pair
    · exact d.single
    · exact d.edges e (List.mem_append.mpr he)
  exact ⟨h.valid,h.stackSep g,h.outSep g,fun j hj => ⟨h.stable eq j hj,h.fetch j hj⟩⟩

end Quic.FrameAck.Registered.PairCall
