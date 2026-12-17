import Proofs.QuicStreamNewOrder
import Proofs.QuicStreamNewRequest

namespace Quic.StreamNew.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)


open Quic.HeapFree (applyWrites)
open Quic.StreamDropRx (readLE_agree readLE_bound)

variable {p : Buffers} {l : Layout} {i n d w : Nat} {m r : Bytes} {x : Bool}

def partialState (x : Bool) (l : Layout) (m r : Bytes) (i n : Nat) :=
  applyWrites ((body x l m r i).take n) (reserve l m i)

theorem partial_before (x : Bool) (l : Layout) (m r : Bytes) (i n : Nat)
    (lo : d + w ≤ l.base.slot i) :
    readLE (partialState x l m r i n) d w = readLE m d w := by
  apply readLE_agree
  intro j hj
  unfold partialState applyWrites
  rw [writes_frame]
  · unfold reserve
    exact if_neg (by omega)
  · intro a ha
    have h : a ∈ body x l m r i := List.mem_of_mem_take ha
    have off : l.base.slot i ≤ a.offset := by
      cases x <;> simp [body] at h <;>
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
    omega

theorem partial_read (x : Bool) (b : StreamFree.Bounds l.base p.extent)
    (m r : Bytes) (i n : Nat) (lo : d + w ≤ l.base.conn + 2192) :
    readLE (partialState x l m r i n) d w = readLE m d w :=
  partial_before _ _ _ _ _ _ (Nat.le_trans lo (root_before b i))

theorem ready_conn (a : Resources m p) (i : Nat) :
    readLE (reserve a.layout (stateBytes m p) i) ConnAt.metadataOffset 8 = ConnAt.tableOffset := by
  have lo := a.input.bounds.root_fit.1
  have hi := root_before (l := a.layout) a.input.bounds i
  unfold fixedBytes at lo
  have h := partial_before false a.layout (stateBytes m p) (requestBytes m p) i 0
    (d := ConnAt.metadataOffset) (w := 8) (by unfold ConnAt.metadataOffset; omega)
  exact h.trans a.input.header.connTable

theorem ready_index (x : Bool) (a : Resources m p) (i : Nat) :
    readLE (staged x a.layout (stateBytes m p) (requestBytes m p) i) StreamAt.metadataOffset 8 =
      a.layout.base.table := by
  have lo := a.input.bounds.root_fit.1
  have hi := root_before (l := a.layout) a.input.bounds i
  unfold fixedBytes at lo
  have h := partial_before x a.layout (stateBytes m p) (requestBytes m p) i 9
    (d := StreamAt.metadataOffset) (w := 8) (by unfold StreamAt.metadataOffset; omega)
  cases x <;> exact h.trans a.input.header.streamTable

theorem eight_bound (m : Bytes) (d : Nat) : readLE m d 8 < 2^64 := by
  have h := readLE_bound m d 8
  rw [show (256:Nat)^8 = 2^64 by decide] at h
  exact h

theorem pending_iff (r : Bytes) :
    ((decode r).pending = true) ↔ BitVec.ofNat 64 (decode r).id = -1 := by
  simp only [Request.pending, beq_iff_eq, noBlock, decode]
  have h := eight_bound r 8
  generalize readLE r 8 8 = x at h ⊢
  constructor
  · intro e; rw [e]; rfl
  · intro e
    have eq := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at eq
    exact eq

end Quic.StreamNew.Registered
