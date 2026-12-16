import Proofs.QuicDropSpaceRecordsRISCV64Step

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w offset)
open Quic.RingTidy (machineWord machineStore wordBytes)
variable {d : Bytes}

theorem asWord (mapping : LinuxMapping) (a : Address) :
    mappedBytes mapping a 8 = machineWord mapping.byteAt a := by
  simp only [mappedBytes,machineWord,wordBytes,BitVec.add_assoc,BitVec.add_zero]
  rfl

theorem Frame.input (f : Frame g m) (h : Grants g) : Mirrors (g.read m) g.a.b.input g.a.raw := by
  intro i hi
  refine Eq.trans ?_ (h.input i hi)
  change UInt8.ofBitVec (g.read m (relativeAddress g.a.b.request i)) =
    UInt8.ofBitVec (g.read g.s (relativeAddress g.a.b.request i))
  unfold Guest.read
  rw [f.ram _ (h.immutable i hi)]

structure Current (g : Guest) (d : Bytes) (m : RAMMachine) : Prop extends Safe g m where
  state : Mirrors (g.read m) g.a.b.ram d

theorem initial (h : Grants g) : Current g g.a.data (saved g) := by
  obtain ⟨ok,out⟩ := safeStart h
  refine ⟨ok,?_⟩
  intro i hi
  refine Eq.trans ?_ (h.data i hi)
  change UInt8.ofBitVec (g.read (saved g) (outAt g i)) = UInt8.ofBitVec (g.read g.s (outAt g i))
  unfold Guest.read
  rw [out _ ⟨fun j hj => Ne.symm (h.disjoint hj hi),by intro _ a;omega⟩]

theorem Current.set (f : Current g d m) (r : Register) (v : RegisterType r)
    (ok : changed r) (other : r ≠ .x2) : Current g d (put m r v) :=
  ⟨f.toSafe.set r v ok other,f.state⟩

theorem Current.assignAt (f : Current g d m) (i : Nat) (r : Register) (v : RegisterType r)
    (ok : changed r) (other : r ≠ .x2) : Current g d (assign g m i r v) :=
  ⟨f.toSafe.assignAt i r v ok other,f.state⟩

theorem Current.write (f : Current g d m) (h : Grants g) {i : Nat} (hi : 13 ≤ i) (hle : i < 16)
    (v : Address) : Current g d (store g m i v) := by
  refine ⟨f.toSafe.write h hi hle v,?_⟩
  intro j hj
  refine Eq.trans ?_ (f.state j hj)
  change UInt8.ofBitVec (g.read (store g m i v) (outAt g j)) = UInt8.ofBitVec (g.read m (outAt g j))
  unfold Guest.read store
  rw [patchWord_outside]
  intro k hk
  rw [← show g.phys (slot g (8 * i + k)) = savePhys g i + BitVec.ofNat 64 k from h.contig hle hk]
  exact Ne.symm (h.disjoint (by omega) hj)

theorem Current.word (f : Current g d m) (h : Grants g) {i : Nat} (hi : i+8 ≤ g.extent) :
    g.word m (outAt g i) = w (readWord d i) := by
  rw [Guest.word,asWord]
  exact f.state.read h.valid.ext hi

def writeState (g : Guest) (m : RAMMachine) (i : Nat) (v : Address) :=
  patchWord m (g.phys (outAt g i)) v

theorem Grants.contigRAM (h : Grants g) {i : Nat} (hi : i+8 ≤ g.extent) (al : i%8 = 0)
    {j : Nat} (hj : j < 8) :
    g.phys (outAt g (i+j)) = g.phys (outAt g i) + w j := by
  unfold outAt
  rw [← along]
  exact h.linear _ (.inr ⟨i,hi,al,rfl⟩) j hj

theorem Grants.different (h : Grants g) {i j : Nat} (hi : i < g.extent) (hj : j < g.extent)
    (ne : i ≠ j) : (g.phys (outAt g i)).toNat ≠ (g.phys (outAt g j)).toNat := by
  intro eq
  have same := congrArg BitVec.toNat (h.unique _ _ (.inr ⟨i,hi,rfl⟩) (.inr ⟨j,hj,rfl⟩)
    (BitVec.eq_of_toNat_eq eq))
  have := h.outBound
  unfold outAt at same
  rw [offNat _ i (by omega),offNat _ j (by omega)] at same
  omega

theorem Safe.writeStateOK (f : Safe g m) (h : Grants g) {i : Nat} (hi : i+8 ≤ g.extent)
    (al : i%8 = 0) (v : Address) : Safe g (writeState g m i v) := by
  refine ⟨⟨?_,?_,f.retains.trans (.patchWordRAM m (g.phys (outAt g i)) v)⟩,?_,?_⟩
  · unfold writeState;rw [wordRegs];exact f.regs
  · intro n hn
    unfold writeState
    rw [patchWord_outside,f.ram n hn]
    intro j hj
    rw [← show g.phys (outAt g (i+j)) = g.phys (outAt g i) + BitVec.ofNat 64 j from h.contigRAM hi al hj]
    exact hn.2 _ (by omega)
  · unfold writeState;rw [wordRegs];exact f.sp
  · intro a ha
    refine Eq.trans (wordSame ?_) (f.kept a ha)
    intro j hj
    unfold slot
    rw [along]
    unfold Guest.read writeState
    rw [patchWord_outside]
    intro k hk
    rw [← show g.phys (outAt g (i + k)) = g.phys (outAt g i) + BitVec.ofNat 64 k from h.contigRAM hi al hk]
    exact h.disjoint (i := 8*a+j) (by omega) (by omega)

theorem Current.update (f : Current g d m) (h : Grants g) {i x : Nat} (hi : i+8 ≤ g.extent)
    (al : i%8 = 0) (small : x < 2^64) :
    Current g (writeWord d i x) (writeState g m i (w x)) := by
  refine ⟨f.toSafe.writeStateOK h hi al _,?_⟩
  intro j hj
  refine Eq.trans ?_ (f.state.store h.valid.ext hi x small j hj)
  change j < g.extent at hj
  change UInt8.ofBitVec (g.read (writeState g m i (w x)) (outAt g j)) =
    UInt8.ofBitVec (machineStore (g.read m) (outAt g i) (w x) (outAt g j))
  apply congrArg
  have diff : outAt g j - outAt g i = w j - w i := by unfold outAt relativeAddress w;bv_omega
  have := h.outBound
  unfold machineStore
  rw [diff]
  simp only [w,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  split
  · have idx : (2^64 - i+j)%2^64 = j - i := by omega
    have bound : j - i < 8 := by omega
    unfold Guest.read writeState
    rw [idx,show g.phys (outAt g j) = g.phys (outAt g i) + w (j - i) by
      simpa only [Nat.add_sub_of_le (show i ≤ j by omega)] using h.contigRAM hi al bound]
    exact congrArg (fun b : Option (BitVec 8) => b.getD 0) (patchWord_byte m _ _ (j - i) bound)
  · unfold Guest.read writeState
    rw [patchWord_outside]
    intro k hk
    rw [← show g.phys (outAt g (i + k)) = g.phys (outAt g i) + BitVec.ofNat 64 k from h.contigRAM hi al hk]
    exact h.different hj (by omega) (by omega)


end Quic.DropSpaceRecords.RISCV64
