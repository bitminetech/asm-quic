import Proofs.QuicOnOpenStreamCreated

namespace Quic.OnOpenStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt)

variable {p : Profile} {b : Buffers} {m n : Bytes} {x : Input}

structure Installed (b : Buffers) (x : Input) (m : Bytes) (i : Nat) : Prop where
  opened : x.opened = some i
  prepared : Prepared x i
  state : Mirror x.extent (view m b.state) (x.allocated i)
  actions : Mirror x.capacity (view m b.actions) x.actions

theorem AfterCall.list (h : AfterCall p b m n) (g : Geometry p b) (a : Agrees b m x) :
    Mirror x.capacity (view n b.actions) x.actions := by
  rw [← a.capacity]
  intro i hi
  refine Eq.trans ?_ (a.actions i hi)
  have pos := offset_nat g.actions (d := i) (w := 1) hi (by decide)
  have hit : b.list.Contains (b.list.base + BitVec.ofNat 64 i) := by
    unfold Region.Contains
    rw [pos]
    change _ ∧ _ < _ + b.capacity
    omega
  have same := h.data g _ (.inr hit)
  rw [pos] at same
  exact same

theorem AfterCall.outcome (h : AfterCall p b m n) (g : Geometry p b)
    (a : Agrees b m x) (active : x.Active) (k : Staged p b x m)
    (result : Mirror b.extent (view n b.state)
      (StreamNew.result x.layout (view m b.state) (view m (b.request p)))) :
    (x.opened = none ∧ StreamNew.status x.layout (view m b.state) = 1 ∧
      Mirror x.extent (view n b.state) x.arena) ∨
    (StreamNew.status x.layout (view m b.state) = 0 ∧ ∃ i, Installed b x n i) := by
  rw [a.extent] at result
  rw [a.mirror.status a.valid active]
  have outcome := a.mirror.result a.valid active k
  rcases allocate a.valid active k with ⟨no,err,eq⟩|⟨ok,i,opened,eq,created⟩
  · rw [eq] at outcome
    exact .inl ⟨no,err,fun j hj => (result j hj).trans (outcome j hj)⟩
  · rw [eq] at outcome
    exact .inr ⟨ok,i,opened,⟨a.valid,active,created,_,k⟩,fun j hj => (result j hj).trans (outcome j hj),h.list g a⟩

end Quic.OnOpenStream.Registered
