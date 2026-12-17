import Proofs.QuicOnOpenStreamActionData
import Proofs.QuicOnOpenStreamPreserved

namespace Quic.OnOpenStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.Action.Registered (address ByteMemory)

variable {p : Profile} {b : Buffers} {x : Input} {m n : Bytes} {v : Address}

def ActionFrame (p : Profile) (b : Buffers) (m n : Bytes) :=
  ∀ v : Address, ¬ b.list.Contains v → ¬ (Region.mk (b.output p) 8).Contains v →
    n v.toNat = m v.toNat

theorem ActionFrame.word (f : ActionFrame p b m n) (g : Geometry p b)
    (cell : Cell p b v) (below : v.toNat + 8 ≤ (b.output p).toNat ∨ (b.output p).toNat+8 ≤ v.toNat) :
    wordAt n v = wordAt m v := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have pos : (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    offset_nat (r := ⟨v,8⟩) cell.fit (w := 1) hi (by decide)
  rw [← pos]
  exact f _ (fun hit => g.actionsApart (by simp) _ hit (offset_in g.stack cell.read hi))
    (fun hit => (by have low : (b.output p).toNat ≤ (v + BitVec.ofNat 64 i).toNat := hit.1; have high : (v + BitVec.ofNat 64 i).toNat < (b.output p).toNat + 8 := hit.2;omega))

theorem ActionFrame.event (f : ActionFrame p b m n) (g : Geometry p b)
    (a : Agrees b m x) : Mirror 32 (view n b.event) x.event := by
  intro j hj
  have pos := offset_nat g.event (d := j) (w := 1) hj (by decide)
  have mem : b.input.Contains (b.input.base + BitVec.ofNat 64 j) := by
    unfold Region.Contains; rw [pos]; change _ ∧ _ < _ + 32;omega
  have same := f _ (fun hit => g.eventApart (by simp) _ mem hit)
    (fun hit => g.eventApart (by simp) _ mem (submem (Geometry.inStack g.output.1) hit))
  rw [pos] at same
  exact same.trans (a.event j hj)

theorem ActionFrame.arena (f : ActionFrame p b m n) (g : Geometry p b)
    (a : Agrees b m x) : Mirror x.extent (view n b.state) x.arena := by
  intro j hj
  have hi : j < b.extent := by rw [a.extent];exact hj
  have pos := offset_nat g.state (d := j) (w := 1) hi (by decide)
  have mem : b.arena.Contains (b.arena.base + BitVec.ofNat 64 j) := by
    unfold Region.Contains; rw [pos]; change _ ∧ _ < _ + b.extent;omega
  have same := f _ (fun hit => g.stateApart (by simp) _ mem hit)
    (fun hit => g.stateApart (by simp) _ mem (submem (Geometry.inStack g.output.1) hit))
  rw [pos] at same
  exact same.trans (a.state j hi)

structure Appended (p : Profile) (b : Buffers) (x : Input) (n : Bytes) : Prop where
  state : Mirror x.extent (view n b.state) x.arena
  event : Mirror 32 (view n b.event) x.event
  actions : Mirror x.capacity (view n b.actions) (appended x)
  output : 24+x.count+40 ≤ x.capacity →
    wordAt n (b.output p) = BitVec.ofNat 64 (24+x.count)

theorem commit_eq (a : Agrees b m x) :
    (actionKey p b x).commit 6 = x.notification := by
  change Action.append b.capacity x.count ⟨6,40⟩ = _
  rw [a.capacity];rfl

theorem append_result (g : Geometry p b) (a : Agrees b m x) {prior final : ByteMemory}
    (init : ∀ v : Address, m v.toNat = UInt8.ofBitVec (prior v))
    (last : ∀ v : Address, n v.toNat = UInt8.ofBitVec (final v))
    (done : Action.Registered.Completed (actionKey p b x) 6 prior final) :
    ActionFrame p b m n ∧ Appended p b x n := by
  have safe : ActionFrame p b m n := by
    intro v list out
    rw [last,init,done.2.2 v list out]
  refine ⟨safe,safe.arena g a,safe.event g a,?_,?_⟩
  · intro j hj
    have hi : j < b.capacity := by rw [a.capacity];exact hj
    have pos : (address b.actions j).toNat = b.actions.toNat+j :=
      offset_nat g.actions (w := 1) hi (by decide)
    have before : prior (address b.actions j) = (x.actions j).toBitVec := by
      have same := init (address b.actions j)
      rw [pos] at same
      exact congrArg UInt8.toBitVec (same.symm.trans (a.actions j hi))
    have data := done.1 j hi
    rw [commit_eq a] at data
    change final (address b.actions j) = Action.stateByte (fun k => prior (address b.actions k)) x.notification j at data
    unfold view appended
    rw [← pos,last,data]
    change UInt8.ofBitVec (Action.stateByte (fun k => prior (address b.actions k)) _ _) = _
    unfold Action.stateByte
    cases x.notification <;> simp only [before]
  · intro fits
    have ok : x.notification = some ⟨x.count+40,24+x.count,⟨6,40⟩⟩ := by
      simp [Input.notification,Action.append,Action.listHeader,fits]
    apply wordBytes (subvalid g.scratch g.output.1)
    intro j hj
    have out := done.2.1 j hj
    rw [commit_eq a,ok] at out
    rw [last]
    change final (b.output p + BitVec.ofNat 64 j) = Action.byte (24+x.count) j at out
    rw [out]
    have small : 24+x.count < 2^64 := by
      have valid : b.actions.toNat + b.capacity ≤ 2^64 := g.actions
      have cap := a.capacity
      omega
    apply congrArg UInt8.ofBitVec
    apply BitVec.eq_of_toNat_eq
    simp [Action.byte,BitVec.toNat_ushiftRight,Nat.mod_eq_of_lt small]

end Quic.OnOpenStream.Registered
