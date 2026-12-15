import Proofs.QuicStreamLostChild
import Proofs.QuicHistoryReserveMemory

namespace Quic.StreamLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (ByteMemory active wellFormed)
open Quic.RangesRemove (count)
open Quic.StreamLost (Request stateAt requestAt lostRange retryFin update insert)
open Quic.StreamLost.Linked
open Quic.SetLossTimer.RFC9002 (First)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset)
open Quic.HistoryReserve.Registered (put putApart putRead putOther readAgree Covers)
attribute [local irreducible] Write.apply
variable {p : Profile} {d : Data p} {i j n x : Nat} {m data : Bytes} {values : Nat → Address}

def argumentOffset : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 40
  | .linuxRV => 112
  | _ => 96

def slot (b : Buffers) (p : Profile) (i : Nat) := Offset (b.stack p).base i

theorem stackNat (d : Data p) :
    (d.b.stack p).base.toNat = d.b.sp.toNat - frameSize p := by
  have h := d.valid.stack
  have small : frameSize p < 2^64 := by cases p <;> decide
  change (d.b.sp - BitVec.ofNat 64 (frameSize p)).toNat = _
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  rw [show 2^64 - frameSize p + d.b.sp.toNat = 2^64 + (d.b.sp.toNat - frameSize p) by omega]
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem stackAlign (d : Data p) : (d.b.stack p).base.toNat % 16 = p.stack := by
  rw [stackNat]
  have h := d.valid.stack
  have e := d.valid.aligned.2.2
  have f : frameSize p % 16 = 0 := by cases p <;> decide
  omega

theorem slotNat (d : Data p) {i : Nat} (h : i < stackLimit p) :
    (slot d.b p i).toNat = (d.b.stack p).base.toNat + i :=
  offset_nat d.valid.frame (d := i) (w := 1) h (by decide)

theorem slotAlign (d : Data p) {i : Nat} (h : i < stackLimit p) (h8 : i % 8 = 0) :
    (slot d.b p i).toNat % 8 = 0 := by
  rw [slotNat d h]
  have e := stackAlign d
  have f : p.stack % 8 = 0 := by cases p <;> decide
  omega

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

theorem savedFits (d : Data p) (h : i < saveCount p) : (savedAt d i).toNat+8 ≤ 2^64 := by
  have fit := (saveBound h).2
  exact Nat.le_trans (inside_offset d.valid.frame fit (by decide : 0 < 8)).2 d.valid.frame

theorem frameValid (d : Data p) : (d.b.frame p).Valid :=
  Nat.le_trans (Nat.le_of_eq d.stackBase) (Nat.le_of_lt d.b.sp.isLt)

theorem argumentSlot (d : Data p) : slot d.b p (argumentOffset p) = d.b.arg p := by
  apply BitVec.eq_of_toNat_eq
  rw [slotNat d (by cases p <;> decide),stackNat,d.stackArg]
  have h := d.valid.stack
  cases p <;> simp [frameSize,stackLimit,argumentOffset,Profile.stack] at * <;> omega

theorem Data.argNat (d : Data p) {i : Nat} (hi : i ≤ 16) :
    (slot d.b p (argumentOffset p+i)).toNat = (d.b.arg p).toNat+i := by
  have fit : argumentOffset p+24 ≤ stackLimit p := by cases p <;> decide
  rw [← argumentSlot,slotNat d (by omega),slotNat d (by omega),Nat.add_assoc]

structure MemoryView (d : Data p) (saved : Nat → Address) (data : Bytes) (n : Nat)
    (m : Bytes) : Prop where
  bound : n ≤ saveCount p
  bytes : ∀ i, d.outside i → m i = data i
  clean : ∀ a : Address, ¬ d.b.ram.Contains a → data a.toNat = d.m a.toNat
  stack : ∀ i < n, readLE m (savedAt d i).toNat 8 = (saved i).toNat

namespace MemoryView

theorem init (h : m = d.m) : MemoryView d values d.m 0 m :=
  ⟨Nat.zero_le _,fun i _ => congrFun h i,fun _ _ => rfl,fun _ h => by omega⟩

theorem spill (h : MemoryView d values data n m) (fit : j+8 ≤ frameSize p)
    (away : ∀ i < n, Separate j (savePos p i)) :
    MemoryView d values data n (put m (slot d.b p j) x) := by
  have stackBound : j+8 ≤ stackLimit p := Nat.le_trans fit (Nat.sub_le _ _)
  refine ⟨h.bound,?_,h.clean,?_⟩
  · intro z hz
    rw [putOther, h.bytes z hz]
    have r := d.stackBase
    change ¬ ((slot d.b p j).toNat ≤ z ∧ z < (slot d.b p j).toNat+8)
    rw [slotNat d (by omega)]
    unfold Data.outside at hz
    simp only [Buffers.frame] at r hz
    omega
  · intro i hi
    have room := (saveBound (Nat.lt_of_lt_of_le hi h.bound)).2
    have sep := slotSeparate d (by omega) (by omega) (away i hi)
    rw [savedAt,putApart sep]
    exact h.stack i hi

theorem save (h : MemoryView d values data n m) (lt : n < saveCount p) :
    MemoryView d values data (n+1) (put m (savedAt d n) (values n).toNat) := by
  have old := h.spill (x := (values n).toNat) (saveBound lt).1
    (fun _ hi => Or.symm (saveApart hi lt))
  refine ⟨lt,old.bytes,old.clean,?_⟩
  intro i hi
  by_cases eq : i = n
  · subst i;exact putRead (values n).isLt
  · exact old.stack i (by omega)

theorem argument (h : MemoryView d values data n m) (fit : j ≤ 16) :
    MemoryView d values data n (put m (slot d.b p (argumentOffset p+j)) x) := by
  apply h.spill
  · have hj : argumentOffset p+24 ≤ frameSize p := by cases p <;> decide
    omega
  · intro i hi
    have lt := Nat.lt_of_lt_of_le hi h.bound
    cases p <;> simp only [argumentOffset,savePos,saveCount,Separate] at lt ⊢ <;> omega

theorem frame (h : MemoryView d values data n m) (a : Address)
    (ram : ¬ d.b.ram.Contains a) (st : ¬ (d.b.frame p).Contains a) :
    m a.toNat = d.m a.toNat := by
  rw [h.bytes _ _,h.clean a ram]
  have b := d.stackBase
  change ¬ ((d.b.frame p).base.toNat ≤ a.toNat ∧ a.toNat < (d.b.frame p).base.toNat+frameSize p) at st
  unfold Data.outside
  omega

theorem code (h : MemoryView d values data n m) : d.unchangedCode m := by
  intro i hi
  have valid := d.valid.loaded (d.b.code p) (by simp)
  have inCode := HeapAlloc.Registered.offset_in valid.1 (a := d.b.entry)
    (w := (d.b.code p).size) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
  have fr (x) (hit : (d.b.frame p).Contains x) : (d.b.stack p).Contains x :=
    ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (Nat.sub_le _ _) _)⟩
  have eq := h.frame _ (fun ram => valid.2.1 _ ram inCode)
    (fun st => valid.2.2.2.1 _ (fr _ st) inCode)
  have nat : (d.b.entry+BitVec.ofNat 64 i).toNat = d.b.entry.toNat + i :=
    offset_nat valid.1 (d := i) (w := 1) hi (by decide)
  rw [nat] at eq
  exact eq

theorem stateWord (h : MemoryView d values data n m) (fit : i+8 ≤ 352) :
    RangesAdd.readWord m (d.b.state.toNat+i) = RangesAdd.readWord data (d.b.state.toNat+i) :=
  congrArg (BitVec.ofNat 64) (readAgree (m := m) (m' := data) (w := 8) (i := d.b.state.toNat+i)
    (fun _ hj => h.bytes _ (d.outsideSlot (by omega) (by omega))))

theorem requestWord (h : MemoryView d values d.m n m) (fit : i+8 ≤ 24) :
    RangesAdd.readWord m (d.b.request.toNat+i) = RangesAdd.readWord d.m (d.b.request.toNat+i) := by
  refine congrArg (BitVec.ofNat 64) (readAgree (m := m) (m' := d.m) (w := 8) (i := d.b.request.toNat+i) ?_)
  intro j hj
  apply h.bytes
  have h₁ : Covers d.b.input (d.b.request.toNat+i+j) := ⟨by change d.b.request.toNat ≤ _;omega,
    by change _ < d.b.request.toNat+24;omega⟩
  have h₂ := h₁.out d.valid.request d.valid.separated.2.2
  have r := d.stackEnd
  unfold Data.outside
  simp only [Covers,Buffers.frame,Buffers.stack] at h₂ r ⊢
  omega

theorem flags (h : MemoryView d values d.m n m) (yes : retryFin d.s d.q = true) :
    MemoryView d values (StreamLost.mark d.m d.b.state.toNat d.s d.q) n
      (put m (Offset d.b.state 48) (d.s.flags ||| 128).toNat) := by
  have base : (Offset d.b.state 48).toNat = d.b.state.toNat+48 :=
    offset_nat d.valid.state (w := 8) (by decide : 48+8 ≤ 352) (by decide)
  refine ⟨h.bound,?_,?_,?_⟩
  · intro a ha
    simp only [put,Write.apply,base,h.bytes a ha,StreamLost.mark,yes,if_true,StreamLost.writeWord]
  · intro a ha
    apply StreamLost.markOutside
    change ¬ (d.b.state.toNat ≤ a.toNat ∧ a.toNat < d.b.state.toNat+352) at ha
    omega
  · intro j hj
    have fit := saveBound (Nat.lt_of_lt_of_le hj h.bound)
    have apart := d.separate
    have stack := d.stackBase
    rw [putApart]
    · exact h.stack j hj
    · rw [base,savedAt,slotNat d (by omega)]
      simp only [Buffers.frame] at apart stack
      omega

theorem prepared (h : MemoryView d values (StreamLost.mark d.m d.b.state.toNat d.s d.q) n m)
    (args : RangesAdd.requestAt m (d.b.arg p).toNat = lostRange d.s d.q)
    (yes : insert d.s d.q = true) :
    StreamLost.Prepared d.m m d.b.state.toNat (d.b.arg p).toNat d.s d.q := by
  refine ⟨d.ordered,d.small,?_,args,yes⟩
  intro a lo hi
  rw [h.bytes _ (d.outsideSlot (by omega) (by omega))]
  exact StreamLost.markOutside _ _ _ (by omega)

end MemoryView

end Quic.StreamLoss.Registered
