import Expected.QuicFrameCloseEffects
import Proofs.QuicFrameCloseDrainSpace

namespace Quic.FrameClose.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written Spill submem subvalid subinside wordPreserved)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)

variable {p : Profile} {b : Buffers} {v : Address} {xs ys us vs : Stores} {m orig : Bytes}

def privateWord (p : Profile) (b : Buffers) (v : Address) :=
  inside ⟨b.stackBase p,48⟩ v 8 ∧ v.toNat % 8 = 0

def stateWord (b : Buffers) (v : Address) := inside b.arena v 8 ∧ v.toNat % 8 = 0

def destination (p : Profile) (b : Buffers) (v : Address) :=
  stateWord b v ∨ privateWord p b v

def allWords (ok : Address → Prop) (xs : Stores) := ∀ x ∈ xs, ok x.1

theorem privateCell (g : Geometry p b) (d : Nat) (small : d + 8 ≤ 48) (align : d % 8 = 0) :
    privateWord p b (b.stackBase p + BitVec.ofNat 64 d) := by
  have fit := subvalid g.scratch g.childScratch
  refine ⟨inside_offset fit (d := d) small (by decide),?_⟩
  have off := offset_nat fit (d := d) (w := 8) small (by decide)
  change (b.stackBase p + BitVec.ofNat 64 d).toNat = (b.stackBase p).toNat + d at off
  rw [off,g.stack_nat]
  have := g.stackAlign
  have := g.below
  cases p <;> simp only [writable,frame,Profile.stack] at * <;> omega

theorem stateCell (g : Geometry p b) (d : Nat) (small : d + 8 ≤ 2520) (align : d % 8 = 0) :
    stateWord b (b.state + BitVec.ofNat 64 d) := by
  refine ⟨g.stateField small,?_⟩
  have off := offset_nat g.state (d := d) (w := 8) small (by decide)
  simp only [Buffers.arena] at off
  rw [off]
  have := g.stateAlign
  omega

theorem drainChanges (g : Geometry p b) (result : Option ConnDrain.Transition) :
    allWords (stateWord b) (ConnDrain.connectionWrites b.state result) := by
  intro x hx
  cases result with
  | none => cases hx
  | some u =>
    simp only [ConnDrain.connectionWrites,List.mem_append,List.mem_map,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    rcases hx with ⟨_,_,rfl⟩|rfl|rfl|rfl|rfl|rfl|rfl
    · exact stateCell g 80 (by decide) (by decide)
    · exact stateCell g 8 (by decide) (by decide)
    · exact stateCell g 72 (by decide) (by decide)
    · exact stateCell g 2296 (by decide) (by decide)
    · exact stateCell g 2336 (by decide) (by decide)
    · exact stateCell g 2304 (by decide) (by decide)
    · exact stateCell g 2344 (by decide) (by decide)

theorem destination.region (g : Geometry p b) (h : destination p b v) :
    inside b.arena v 8 ∨ inside (b.scratch p) v 8 :=
  h.elim (fun a => .inl a.1) (fun a => .inr (subinside g.childScratch a.1))

theorem destination.fit (g : Geometry p b) (h : destination p b v) : v.toNat + 8 ≤ 2^64 :=
  (h.region g).elim (subvalid g.state) (subvalid g.scratch)

theorem View.both (h : View b m orig) (v w : Address) :
    View b (written m v w) (written orig v w) := by
  intro x hx
  unfold written Write.apply
  dsimp only
  rw [h x hx]

structure StorePlan (p : Profile) (b : Buffers) (actual visible : Stores) : Prop where
  safe : allWords (destination p b) actual
  agrees : ∀ m orig, View b m orig → View b (applyWords m actual) (applyWords orig visible)

theorem applyAppend (m : Bytes) (xs ys : Stores) :
    applyWords m (xs ++ ys) = applyWords (applyWords m xs) ys :=
  List.foldl_append

theorem StorePlan.join (x : StorePlan p b xs us) (y : StorePlan p b ys vs) :
    StorePlan p b (xs ++ ys) (us ++ vs) := by
  refine ⟨fun w h => (List.mem_append.mp h).elim (x.safe w) (y.safe w),?_⟩
  intro m orig z
  rw [applyAppend,applyAppend]
  exact y.agrees _ _ (x.agrees _ _ z)

theorem publicStores (p : Profile) (x : allWords (stateWord b) xs) : StorePlan p b xs xs := by
  refine ⟨fun w h => .inl (x w h),?_⟩
  induction xs with
  | nil => exact fun _ _ v => v
  | cons w ws ih =>
    intro m orig v
    exact ih (fun z h => x z (List.mem_cons_of_mem _ h)) _ _ (v.both w.1 w.2)

theorem privateStores (g : Geometry p b) (x : allWords (privateWord p b) xs) :
    StorePlan p b xs [] := by
  refine ⟨fun w h => .inr (x w h),?_⟩
  induction xs with
  | nil => exact fun _ _ v => v
  | cons w ws ih =>
    intro m orig v
    have ok := subinside g.childScratch (x w List.mem_cons_self).1
    exact ih (fun z h => x z (List.mem_cons_of_mem _ h)) _ _ (v.stack g (Geometry.inStack ok) w.2)

def interleave (xs temp extra : Stores) (k : Nat) :=
  xs.take k ++ temp ++ (xs.drop k).take 1 ++ extra ++ (xs.drop k).drop 1

theorem interleavePlan (g : Geometry p b) (h : allWords (stateWord b) xs)
    (temp : allWords (privateWord p b) us) (extra : allWords (privateWord p b) vs) (k : Nat) :
    StorePlan p b (interleave xs us vs k) xs := by
  have left : allWords (stateWord b) (xs.take k) := fun w hw => h w (List.mem_of_mem_take hw)
  have right : allWords (stateWord b) (xs.drop k) := fun w hw => h w (List.mem_of_mem_drop hw)
  have first : allWords (stateWord b) ((xs.drop k).take 1) :=
    fun w hw => right w (List.mem_of_mem_take hw)
  have last : allWords (stateWord b) ((xs.drop k).drop 1) :=
    fun w hw => right w (List.mem_of_mem_drop hw)
  have plan := ((((publicStores p left).join (privateStores g temp)).join
    (publicStores p first)).join (privateStores g extra)).join (publicStores p last)
  simp only [List.append_nil,List.append_assoc,List.take_append_drop] at plan
  simpa only [interleave,List.append_assoc] using plan

end Quic.FrameClose.Registered
