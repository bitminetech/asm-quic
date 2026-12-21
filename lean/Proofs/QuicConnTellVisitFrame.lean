import Proofs.QuicConnTellStepResult

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamTell.Registered (read64At Matches byteRun)
open Quic.StreamDropRx (view_read readLE_bound)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {b : Buffers} {p : Profile} {m t : Bytes} {slots : List (Nat × Address)}
    {q : Request} {c : Cursor} {prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {out : StreamTell.State} {l : Layout}


open Quic.HeapFree.Registered (inside)
variable {ret : Address} {child : StreamTell.Registered.Callee → Address}

theorem visitFit (p : Profile) : sharedOffset p + 40 + 8 ≤ frame p := by cases p <;> decide

theorem Geometry.visitorBelow (g : Geometry p b) :
    StreamTell.Registered.writable p ≤ (childSP p b).toNat := by
  have h := g.below
  unfold writable depth at h
  rw [childSP,g.nested_sp,g.fp_nat]
  omega

theorem Geometry.visitorBase (g : Geometry p b) :
    ((visitor p b ret child prior x xs).stackBase p).toNat = (b.stackBase p).toNat := by
  have lo := g.visitorBelow
  unfold visitor StreamTell.Registered.Buffers.stackBase
  dsimp only
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat];omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),childSP,g.nested_sp,g.child_nat]
  unfold depth
  omega

theorem Geometry.visitorStack (g : Geometry p b) :
    inside (b.scratch p) ((visitor p b ret child prior x xs).stackBase p)
      (StreamTell.Registered.writable p+p.stack) := by
  simp only [inside,Buffers.scratch,g.visitorBase,writable,depth]
  omega

structure VisitFrame (p : Profile) (b : Buffers) (m t : Bytes) (a z : Nat) : Prop where
  enough : 24+z ≤ b.capacity
  keep : ∀ v : Address, ¬ b.state.Contains v →
    (¬ (b.scratch p).Contains v ∨ (b.fp p).toNat ≤ v.toNat ∧
      ¬ (Region.mk (scratchAt p b 40) 8).Contains v) →
    (v.toNat < b.actions.toNat+16 ∨ b.actions.toNat+24 ≤ v.toNat) →
    (v.toNat < b.actions.toNat+(24+a) ∨ b.actions.toNat+(24+z) ≤ v.toNat) →
    t v.toNat = m v.toNat

theorem Walking.frame (src : Walking b m q c prior (x::xs) tx) (g : Geometry p b)
    (stage : Staged p b m q c x)
    (run : StreamTell.Registered.Delivery p (visitor p b ret child prior x xs) m t x.queue (tx x.index)) :
    VisitFrame p b m t c.count (outcome q c x).count := by
  obtain ⟨req,st⟩ := stage.args (ret := ret) (child := child) (prior := prior) (xs := xs)
    (src.pending.owned x List.mem_cons_self).fields
  have fr := run.frame
  rw [req,st] at fr
  have cap : q.extent = b.capacity := by rw [← src.request];rfl
  refine ⟨cap ▸ src.valid.tail.count,?_⟩
  intro v state safe h k
  refine fr v state ?_ ?_ h k
  · intro hit
    rcases safe with away|⟨above,_⟩
    · apply away
      apply submem (g.visitorStack (ret := ret) (child := child) (prior := prior) (x := x) (xs := xs))
      simp only [Region.Contains,StreamTell.Registered.Buffers.scratch] at *
      omega
    · have below := g.below
      simp only [Region.Contains,StreamTell.Registered.Buffers.scratch,g.visitorBase] at hit
      unfold writable depth at below
      rw [g.child_nat] at hit
      have := g.fp_nat
      unfold depth at hit
      omega
  · intro hit
    rcases safe with away|⟨_,miss⟩
    · exact away (submem (g.frameWord (visitFit p) (by decide)) hit)
    · exact miss hit

variable {a z : Nat}

theorem VisitFrame.outside (fr : VisitFrame p b m t a z) {v : Address}
    (safe : untouched p b v) : t v.toNat = m v.toNat := by
  have miss : ¬ (b.actions.toNat ≤ v.toNat ∧ v.toNat < b.actions.toNat+b.capacity) := safe.2.1
  have := fr.enough
  exact fr.keep _ safe.1 (.inl safe.2.2) (by omega) (by omega)

theorem VisitFrame.list (fr : VisitFrame p b m t a z) (g : Geometry p b) {v : Address}
    (hit : b.list.Contains v)
    (head : v.toNat < b.actions.toNat+16 ∨ b.actions.toNat+24 ≤ v.toNat)
    (body : v.toNat < b.actions.toNat+(24+a) ∨ b.actions.toNat+(24+z) ≤ v.toNat) :
    t v.toNat = m v.toNat := by
  refine fr.keep _ (fun bad => (List.pairwise_cons.mp g.apart).1 _ (by simp) v bad hit)
    (.inl fun bad => ?_) head body
  exact (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) v hit
    (submem (Geometry.scratchStack p b) bad)

theorem VisitFrame.header (fr : VisitFrame p b m t a z) (g : Geometry p b)
    {d : Nat} (fit : d+8 ≤ 16) :
    readLE t (b.actions.toNat+d) 8 = readLE m (b.actions.toNat+d) 8 := by
  have h : d+8 ≤ 24 := by omega
  have area := g.headerRead h
  apply headerEq g h
  apply sameWord (subvalid g.list area) ⟨Nat.le_refl _,Nat.le_refl _⟩
  intro v hit
  refine fr.list g (submem area hit) ?_ ?_ <;>
    simp only [Region.Contains,g.listNat h] at hit <;> omega

theorem Walking.delivered (src : Walking b m q c prior (x::xs) tx) (g : Geometry p b)
    (stage : Staged p b m q c x)
    (run : StreamTell.Registered.Delivery p (visitor p b ret child prior x xs) m t x.queue (tx x.index)) :
    Nonempty (StepResult p b m t q c prior x xs tx src) ∧
      VisitFrame p b m t c.count (outcome q c x).count := by
  have fr := src.frame g stage run
  exact ⟨src.next g stage run (reserveEq g (fun _ hit => fr.outside (g.protectedRead (by simp) hit)))
    ((fr.header g (d := 0) (by decide)).trans src.capacity)
    ((fr.header g (d := 8) (by decide)).trans src.offset),fr⟩

end Quic.ConnTell.Registered
