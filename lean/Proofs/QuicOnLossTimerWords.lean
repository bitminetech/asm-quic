import Proofs.QuicOnLossTimerScope
import Proofs.QuicStreamDropRxView
import Proofs.QuicOnLossTimerSaving

namespace Quic.OnLossTimer.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt)

variable {p : Profile} {l : Load p} {c : Calls p} {b : Buffers} {mem m : Bytes}

def Mirror (n : Nat) (a b : Bytes) := ∀ i < n, a i = b i

theorem View.region (h : View b mem m) {r : Region} (valid : r.Valid)
    (which : r = b.input ∨ r = b.arena) :
    Mirror r.size (view mem r.base) (view m r.base) := by
  intro i hi
  have pos := offset_nat valid (d := i) (w := 1) hi (by decide)
  have hit : r.Contains (r.base + BitVec.ofNat 64 i) := by
    unfold Region.Contains
    rw [pos]
    omega
  have atByte := h (r.base + BitVec.ofNat 64 i) (by rcases which with rfl|rfl <;> simp [hit])
  rw [pos] at atByte
  exact atByte

theorem read_view (m : Bytes) (base : Address) (d n : Nat) :
    readLE (view m base) d n = readLE m (base.toNat+d) n := by
  apply StreamDropRx.readLE_agree
  intro i hi
  simp only [view, Nat.add_assoc]


open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subvalid)

structure Word (p : Profile) (b : Buffers) (mem : Bytes) (v w : Address) : Prop where
  scope : reads p b v 8
  fit : v.toNat + 8 ≤ 2^64
  align : v.toNat % 8 = 0
  value : wordAt mem v = w

theorem regionWord {r : Region} {v : Address} {d w : Nat} {a : Bytes}
    (ok : r.Valid) (al : r.base.toNat % 8 = 0)
    (permit : ∀ z, inside r z 8 → reads p b z 8)
    (fit : d + 8 ≤ r.size) (align : d % 8 = 0)
    (addr : v = r.base + BitVec.ofNat 64 d)
    (agree : Mirror r.size (view mem r.base) a)
    (value : readLE a d 8 = w) : Word p b mem v (BitVec.ofNat 64 w) := by
  subst v
  have within := inside_offset ok fit (by decide)
  have nat := offset_nat ok fit (by decide)
  refine ⟨permit _ within,subvalid ok within,by omega,?_⟩
  have bytes := StreamDropRx.view_read (original := a) agree fit
  rw [wordAt,nat,← read_view,bytes,value]

theorem View.request (h : View b mem m) (g : Geometry p b)
    (a : readLE m b.request.toNat 8 = b.conn) :
    Word p b mem b.request (BitVec.ofNat 64 b.conn) := by
  have same := h.region g.argsValid (.inl rfl)
  apply regionWord (r := b.input) (d := 0) g.argsValid g.requestAlign (fun _ ok => .inl ok)
    (Nat.le_refl 8) (by decide) (BitVec.add_zero _).symm same
  rw [read_view,Nat.add_zero]
  exact a

theorem arenaWord (g : Geometry p b) {d : Nat} {a : Bytes}
    (agree : Mirror b.extent (view mem b.state) a)
    (fit : d + 8 ≤ b.extent) (al : d % 8 = 0) :
    Word p b mem (b.state + BitVec.ofNat 64 d) (BitVec.ofNat 64 (readLE a d 8)) :=
  regionWord g.state g.stateAlign (fun _ ok => .inr (.inl ok)) fit al rfl agree rfl

end Quic.OnLossTimer.Registered
