import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveMemory

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc (Bytes readLE Write)
attribute [local irreducible] readLE Write.apply

variable {m₀ m m' data : Bytes} {n i j x : Nat}

def saveCount : Profile → Nat
  | .linuxRV => 13
  | .linuxX86 | .windowsX86 | .macosX86 => 6
  | _ => 12

def savePos : Profile → Nat → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => fun i => 120-8*i
  | _ => fun i => 8*i

def savedAt (d : Data p) (i : Nat) := slot d.b p (savePos p i)

theorem saveBound (hi : i < saveCount p) :
    savePos p i + 8 ≤ frameSize p ∧ savePos p i + 8 ≤ stackLimit p := by
  cases p <;> simp only [saveCount,savePos,frameSize,stackLimit,Profile.stack] at * <;> omega

def Separate (i j : Nat) := i+8 ≤ j ∨ j+8 ≤ i

theorem saveApart (hi : i < j) (hj : j < saveCount p) : Separate (savePos p i) (savePos p j) := by
  cases p <;> simp only [saveCount,savePos,Separate] at * <;> omega

theorem payloadApart (hi : i < saveCount p) : Separate (argumentOffset p+8) (savePos p i) := by
  cases p <;> simp only [saveCount,savePos,argumentOffset,Separate] at * <;> omega

theorem slotSeparate (d : Data p) (hi : i < stackLimit p) (hj : j < stackLimit p)
    (sep : Separate i j) : Separate (slot d.b p i).toNat (slot d.b p j).toNat := by
  rw [slotNat d hi,slotNat d hj]
  unfold Separate at *
  omega

theorem ramOutside (d : Data p) (hi : i+8 ≤ stackLimit p) :
    (slot d.b p i).toNat + 8 ≤ d.b.state.toNat ∨
      d.b.state.toNat + d.b.extent ≤ (slot d.b p i).toNat :=
  (splitRegions ((slotWithin d hi).right d.valid.separated.2.1)
    (extentPos d) (by exact Nat.zero_lt_succ _)).symm

theorem readStackStable (d : Data p) (hi : i+8 ≤ stackLimit p)
    (h : ∀ j, ¬ Covers d.b.ram j → m' j = m j) :
    readLE m' (slot d.b p i).toNat 8 = readLE m (slot d.b p i).toNat 8 := by
  have apart := ramOutside d hi
  apply readAgree
  intro j hj
  apply h
  change ¬ (d.b.state.toNat ≤ _ ∧ _ < d.b.state.toNat + d.b.extent)
  omega

theorem readStackAlloc (d : Data p) (hi : i+8 ≤ stackLimit p)
    (sep : Separate (argumentOffset p+8) i) :
    readLE (HeapAlloc.Registered.outputBytes m d.allocBuffers) (slot d.b p i).toNat 8 =
      readLE m (slot d.b p i).toNat 8 := by
  have bound := argBounds p
  have apart := ramOutside d hi
  have pl := slotSeparate d (by omega) (by omega) sep
  unfold Separate at pl
  apply readAgree
  intro j hj
  simp only [HeapAlloc.Registered.outputBytes,Data.allocBuffers]
  rw [if_neg (by omega),if_neg (by omega)]

structure MemoryView (d : Data p) (initial : Bytes) (saved : Nat → Address)
    (data : Bytes) (n : Nat) (m : Bytes) : Prop where
  bound : n ≤ saveCount p
  frame : Preserves d initial m
  state : Matches m d.b.ram data
  stack : ∀ i < n, readLE m (savedAt d i).toNat 8 = (saved i).toNat

variable {values : Nat → Address}

namespace MemoryView

theorem init (state : Matches m d.b.ram data) : MemoryView d m values data 0 m :=
  ⟨Nat.zero_le _,fun _ _ _ => rfl,state,fun _ h => by omega⟩

theorem spill (h : MemoryView d m₀ values data n m) (fit : j+8 ≤ frameSize p)
    (away : ∀ i < n, Separate j (savePos p i)) :
    MemoryView d m₀ values data n (put m (slot d.b p j) x) := by
  have stackBound : j+8 ≤ stackLimit p := Nat.le_trans fit (Nat.sub_le _ _)
  refine ⟨h.bound,h.frame.slotWrite fit,?_,?_⟩
  · intro z hz
    rw [putOther, h.state z hz]
    have r := ramOutside d stackBound
    change z < d.b.extent at hz
    change ¬ ((slot d.b p j).toNat ≤ d.b.state.toNat + z ∧
      d.b.state.toNat + z < (slot d.b p j).toNat + 8)
    omega
  · intro i hi
    have room := (saveBound (Nat.lt_of_lt_of_le hi h.bound)).2
    have sep := slotSeparate d (by omega) (by omega) (away i hi)
    rw [savedAt,putApart sep]
    exact h.stack i hi

theorem save (h : MemoryView d m₀ values data n m) (lt : n < saveCount p) :
    MemoryView d m₀ values data (n+1) (put m (savedAt d n) (values n).toNat) := by
  have old := h.spill (x := (values n).toNat) (saveBound lt).1
    (fun _ hi => Or.symm (saveApart hi lt))
  refine ⟨lt,old.frame,old.state,?_⟩
  intro i hi
  by_cases eq : i = n
  · subst i;exact putRead (values n).isLt
  · exact old.stack i (by omega)

theorem store (h : MemoryView d m₀ values data n m) (fit : i+8 ≤ d.b.extent) :
    MemoryView d m₀ values ((Write.mk i 8 x).apply data) n (put m (Offset d.b.state i) x) := by
  refine ⟨h.bound,h.frame.ramWrite fit,h.state.put d.valid.state fit,?_⟩
  intro j hj
  refine Eq.trans ?_ (h.stack j hj)
  apply readStackStable d (saveBound (Nat.lt_of_lt_of_le hj h.bound)).2
  have sub : Within ⟨Offset d.b.state i,8⟩ d.b.ram :=
    inside_offset d.valid.state fit (by decide : 0 < 8)
  exact fun _ no => putOther (fun hit => no (sub.covers hit))

theorem afterRelease {newData : Bytes} (h : MemoryView d m₀ values data n m)
    (other : ∀ i, ¬ Covers d.b.ram i → m' i = m i)
    (state : Matches m' d.b.ram newData) : MemoryView d m₀ values newData n m' :=
  ⟨h.bound,h.frame.trans (fun i a _ => other i a),state,fun i hi =>
    (readStackStable d (saveBound (Nat.lt_of_lt_of_le hi h.bound)).2 other).trans (h.stack i hi)⟩

theorem afterAlloc {newData : Bytes} (h : MemoryView d m₀ values data n m)
    (mem : m' = HeapAlloc.Registered.outputBytes m d.allocBuffers)
    (state : Matches m' d.b.ram newData) : MemoryView d m₀ values newData n m' := by
  subst m'
  refine ⟨h.bound,h.frame.trans ?_,state,?_⟩
  · have fit : argumentOffset p+8+8 ≤ frameSize p := by cases p <;> decide
    have sub : Within d.allocBuffers.payloadRegion (d.b.frame p) :=
      inside_offset ((frameWithin d).valid d.valid.frame) fit (by decide : 0 < 8)
    intro i ram frame
    have no : ¬ Covers d.allocBuffers.payloadRegion i := fun hit => frame (sub.covers hit)
    exact (if_neg no).trans (if_neg ram)
  · intro i hi
    have lt := Nat.lt_of_lt_of_le hi h.bound
    exact (readStackAlloc d (saveBound lt).2 (payloadApart lt)).trans (h.stack i hi)

end MemoryView


end Quic.HistoryReserve.Registered
