import Proofs.QuicStreamResetLocalRISCV64Bytes
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}

open Quic.StreamDrop (readLE_agree)

abbrev initialBytes (a : Invocation) := bytes a a.initial
abbrev origin (a : Invocation) := streamOf (initialBytes a) (buffers a)
abbrev errorCode (a : Invocation) := errorOf (initialBytes a) (buffers a)
abbrev original (a : Invocation) := arena (initialBytes a) (buffers a)
abbrev current (a : Invocation) (t : RAMMachine) := arena (bytes a t) (buffers a)
abbrev streamPtr (a : Invocation) := (buffers a).state + BitVec.ofNat 64 (origin a)

def event (p : Buffers) (i : Nat) (data : List (Quic.HeapFree.Registered.Access × Address × Nat) := []) : Event :=
  ⟨address p.entry i,fetchWidth (address p.entry i) i,data⟩

theorem HasWord.revalue {n : Nat} {v w : Address} (h : HasWord s n v)
    (eq : v = w) : HasWord s n w := eq ▸ h

def MemoryFrame (allow : Address → Prop) (before final : Bytes) :=
  ∀ v, ¬ allow v → final v.toNat = before v.toNat

theorem MemoryFrame.trans {allow : Address → Prop} {m n t : Bytes} (h : MemoryFrame allow m n)
    (k : MemoryFrame allow n t) : MemoryFrame allow m t :=
  fun v out => (k v out).trans (h v out)

theorem MemoryFrame.weaken {allow more : Address → Prop} {m n : Bytes} (h : MemoryFrame allow m n)
    (le : ∀ v, allow v → more v) : MemoryFrame more m n :=
  fun v out => h v fun hit => out (le v hit)

theorem MemoryFrame.store (m : Bytes) {r : Region} (v w : Address) (fit : inside r v 8) :
    MemoryFrame r.Contains m (written m v w) := by
  intro x outside
  rcases fit with ⟨lo,hi⟩
  unfold written Write.apply
  dsimp only
  rw [if_neg (by unfold Region.Contains at outside; omega)]

theorem MemoryFrame.state {m n : Bytes} (h : MemoryFrame p.stackWrite.Contains m n)
    (geo : Geometry .linuxRV p) : ∀ i < p.extent, arena n p i = arena m p i := by
  intro i lt
  have fit : i+1 ≤ p.extent := lt
  have eq : (ptr p i).toNat = p.state.toNat + i := offset_nat geo.stateValid fit (by decide : 0 < 1)
  have mem : p.stateRegion.Contains (ptr p i) := by
    change p.state.toNat ≤ (ptr p i).toNat ∧ (ptr p i).toNat < p.state.toNat+p.extent
    omega
  unfold arena
  rw [← eq]
  exact h _ (geo.stateApart (p.stackRead .linuxRV) (by simp) _ mem)

theorem MemoryFrame.stack {m n : Bytes} (h : MemoryFrame p.stateRegion.Contains m n)
    (geo : Geometry .linuxRV p) {d : Nat} (fit : d+8 ≤ 16) :
    wordAt n (slot p d) = wordAt m (slot p d) := by
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro j hj
  have inside := offset_in geo.stackValid (stackFit geo fit).1 hj
  have endFit := (stackFit geo fit).2.2
  have nat : (slot p d+BitVec.ofNat 64 j).toNat = (slot p d).toNat+j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [← nat]
  exact h _ fun state => geo.stateApart (p.stackRead .linuxRV) (by simp) _ state inside



structure Control (a : Invocation) (s : RAMMachine) : Prop where
  sp : HasWord s 2 (frame (buffers a))
  state : HasWord s 10 (buffers a).state
  offset : HasWord s 11 (buffers a).offset
  link : wordAt (bytes a s) (slot (buffers a) 8) = (buffers a).ret
  memory : MemoryFrame (allowed (buffers a)) (bytes a a.initial) (bytes a s)


end Quic.StreamResetLocal.RISCV64
