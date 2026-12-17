import Proofs.QuicOnOpenStreamBorrow

namespace Quic.OnOpenStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

variable {p : Profile} {b : Buffers} {v : Address} {m n orig : Bytes} {x : Input}

def AfterCall (p : Profile) (b : Buffers) (m n : Bytes) :=
  ∀ v, StreamNew.Registered.untouched p (b.newBuffers p) v → n v.toNat = m v.toNat

theorem Geometry.outsideCreate (g : Geometry p b) (h : untouched p b v) :
    StreamNew.Registered.untouched p (b.newBuffers p) v :=
  ⟨h.1,fun bad => h.2.2 (submem g.createWrite bad)⟩

theorem AfterCall.data (h : AfterCall p b m n) (g : Geometry p b)
    (v : Address) (hv : b.input.Contains v ∨ b.list.Contains v) : n v.toNat = m v.toNat := by
  apply h
  constructor
  · intro ram
    change b.arena.Contains v at ram
    rcases hv with a|a
    · exact g.eventApart (by simp) v a ram
    · exact g.stateApart (by simp) v ram a
  · intro st
    have hit := submem (Geometry.inStack g.createWrite) st
    rcases hv with a|a
    · exact g.eventApart (by simp) v a hit
    · exact g.actionsApart (by simp) v a hit

theorem AfterCall.word (h : AfterCall p b m n) (g : Geometry p b)
    (cell : Cell p b v) (above : (b.fp p).toNat ≤ v.toNat) :
    wordAt n v = wordAt m v := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have pos : (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    offset_nat (r := ⟨v,8⟩) cell.fit (w := 1) hi (by decide)
  rw [← pos]
  apply h
  refine ⟨fun hit => g.stateApart (by simp) _ hit (offset_in g.stack cell.read hi),?_⟩
  intro st
  have hi := g.child_nat
  have low := g.newLow
  have stack := g.stack_nat
  have fp := g.fp_nat
  have below := g.below
  change (Region.mk ((b.newBuffers p).stackBase p) (StreamNew.Registered.stackWritable p)).Contains _ at st
  unfold Region.Contains at st
  dsimp only at st
  unfold writable at stack below
  omega

theorem AfterCall.request (h : AfterCall p b m n) (g : Geometry p b) (k : Staged p b x m) :
    wordAt n (b.request p) = x.offset := by
  have cell : Cell p b (b.request p) :=
    ⟨Geometry.inStack g.outputFit,g.outputFit,subvalid g.scratch g.outputFit,g.request.2.2⟩
  unfold Staged StreamNew.decode Input.request at k
  have first := (StreamNew.Request.mk.inj k).1
  change readLE (view m (b.request p)) 0 8 = x.offset.toNat at first
  rw [read_view,Nat.add_zero] at first
  rw [h.word g cell (by have := g.request.2.1;omega),wordAt,first,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Agrees.mirror (h : Agrees b m x) : Mirror x.extent (view m b.state) x.arena := by
  rw [← h.extent]
  exact h.state

theorem AfterCall.noSlot (h : AfterCall p b m n) (g : Geometry p b) (v : View b m orig)
    (a : Agrees b m x) (same : Mirror x.extent (view n b.state) x.arena) :
    View b n orig := by
  intro q hq
  refine Eq.trans ?_ (v _ hq)
  rcases hq with event|ram|list
  · exact h.data g _ (.inl event)
  · let i := q.toNat - b.state.toNat
    change b.state.toNat ≤ q.toNat ∧ q.toNat < b.state.toNat + b.extent at ram
    have hi : i < x.extent := by unfold i;rw [← a.extent];omega
    have eq := (same i hi).trans (a.mirror i hi).symm
    unfold view i at eq
    rw [Nat.add_sub_of_le ram.1] at eq
    exact eq
  · exact h.data g _ (.inr list)

def creationKey (p : Profile) (b : Buffers) (x : Input) : StreamNew.Registered.Public :=
  ⟨b.newBuffers p,x.layout,true,StreamNew.selected x.layout x.arena⟩

theorem creationKey_same {y : Input} (h : Public x y) (a : x.Active) :
    creationKey p b x = creationKey p b y := by
  rw [creationKey,creationKey,h.selected a,h.layout]

theorem child_key (a : Agrees b m x) (k : Staged p b x m) (ok : x.Active)
    {q : StreamNew.Registered.Buffers} (r : StreamNew.Registered.Resources m q)
    (shape : q = b.newBuffers p) (layout : r.layout = x.layout) :
    StreamNew.Registered.publicKey r = creationKey p b x := by
  subst q
  unfold StreamNew.Registered.publicKey
  rw [layout]
  change StreamNew.Registered.Public.mk _ _ (StreamNew.decode (view m (b.request p))).pending
    (StreamNew.selected x.layout (view m b.state)) = _
  rw [a.mirror.choice a.valid ok,show StreamNew.decode (view m (b.request p)) = x.request from k]
  rfl

end Quic.OnOpenStream.Registered
