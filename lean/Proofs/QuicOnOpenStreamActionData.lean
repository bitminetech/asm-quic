import Proofs.QuicOnOpenStreamNotify
import Proofs.QuicActionGeometry

namespace Quic.OnOpenStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.Action.Registered (address addressNat)

variable {p : Profile} {b : Buffers} {x : Input} {m : Bytes}

structure ActionData (p : Profile) (b : Buffers) (x : Input) (read : Address → Address) : Prop where
  capacity : (read b.actions).toNat = b.capacity
  offset : read (address b.actions 8) = 24
  count : (read (address b.actions 16)).toNat = x.count
  kind : read (b.appendArg p) = 6
  size : (read (address (b.appendArg p) 8)).toNat = 40

theorem Agrees.listWord (h : Agrees b m x) (g : Geometry p b)
    (d : Nat) (hd : d + 8 ≤ 24) {read : Address → Address}
    (word : ∀ v : Address, v.toNat + 8 ≤ 2^64 → read v = wordAt m v) :
    (read (address b.actions d)).toNat = readLE x.actions d 8 := by
  have ok := h.valid.used
  have cap := h.capacity
  have fit : d + 8 ≤ b.capacity := by omega
  have valid : b.actions.toNat + b.capacity ≤ 2^64 := g.actions
  have pos : (address b.actions d).toNat = b.actions.toNat + d :=
    offset_nat g.actions fit (by decide)
  have mirror : Mirror b.capacity (view m b.actions) x.actions := h.actions
  rw [word _ (by omega),wordAt,pos,← read_view,mirror.read d 8 fit,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (StreamDropRx.readLE_bound _ _ 8)]

theorem actionData (g : Geometry p b) (h : Agrees b m x) (a : Notice p b m)
    {read : Address → Address}
    (word : ∀ v : Address, v.toNat + 8 ≤ 2^64 → read v = wordAt m v) :
    ActionData p b x read := by
  have arg : (b.appendArg p).toNat + 16 ≤ 2^64 := subvalid g.scratch g.arg.1
  have size : (address (b.appendArg p) 8).toNat = (b.appendArg p).toNat + 8 :=
    addressNat (by omega)
  have cap := h.listWord g 0 (by decide) word
  rw [Action.Registered.address0,h.valid.capacity,← h.capacity] at cap
  refine ⟨cap,BitVec.eq_of_toNat_eq ((h.listWord g 8 (by decide) word).trans h.valid.payload),
    (h.listWord g 16 (by decide) word).trans h.valid.length,(word _ (by omega)).trans a.1,?_⟩
  rw [word _ (by omega)]
  exact congrArg BitVec.toNat a.2

end Quic.OnOpenStream.Registered
