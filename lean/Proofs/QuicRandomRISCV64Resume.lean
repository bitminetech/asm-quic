import Proofs.QuicRandomRISCV64Middle
import Proofs.QuicRandomLoop


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len : Nat} {next v x y : Address}

def cursor (s : RAMMachine) (i : Nat) := offset (dst s) i

def material (p : Placement) (s z : RAMMachine) :=
  block (collect (view p s).byteAt (key s) 32) (rd p z (counter s))

structure Keep (p : Placement) (s z t : RAMMachine) (off k : Nat) : Prop where
  slots : Slots p s t
  count : rd p t (counter s) = rd p z (counter s) + 1
  digest : collect (view p t).byteAt (digestPtr s) 32 = material p s z
  prefixKept : ∀ i < off, (view p t).byteAt (cursor s i) = (view p z).byteAt (cursor s i)
  filled : ∀ j < k, (view p t).byteAt (cursor s (off+j)) = (view p t).byteAt (offset (digestPtr s) j)

theorem Keep.same (h : Keep p s z t off k) (mem : u.mem = t.mem) : Keep p s z u off k := by
  have eq : view p u = view p t := by unfold view;rw [mem]
  constructor
  · unfold Slots; rw [eq];exact h.slots
  · unfold rd;rw [eq];exact h.count
  · rw [eq];exact h.digest
  · rw [eq];exact h.prefixKept
  · rw [eq];exact h.filled

structure Live (p : Placement) (base : Address) (s z t : RAMMachine) (pc off m k : Nat) : Prop where
  pos : At p base s t pc
  sp : HasWord t 2 (stack s)
  bp : HasWord t 25 (node s)
  rem : HasWord t 19 (BitVec.ofNat 64 m)
  init : Native.Initialized t
  keep : Keep p s z t off k

theorem Live.setReg (h : Live p base s z t pc off m k) (pos : At p base s (set t next j v) pc2)
    (a : xreg 2 ≠ xreg j) (b : xreg 25 ≠ xreg j) (c : xreg 19 ≠ xreg j) :
    Live p base s z (set t next j v) pc2 off m k := by
  refine ⟨pos,h.sp.keep a,h.bp.keep b,h.rem.keep c,?_,h.keep.same rfl⟩
  repeat apply Native.initialized_put
  exact h.init

theorem Live.jump (h : Live p base s z t pc off m k) (pos : At p base s (jumped t x y) pc2) :
    Live p base s z (jumped t x y) pc2 off m k := by
  refine ⟨pos,h.sp.jump,h.bp.jump,h.rem.jump,?_,h.keep.same rfl⟩
  repeat apply Native.initialized_put
  exact h.init

theorem Live.skip (h : Live p base s z t pc off m k) (pos : At p base s (skipped t x) pc2) :
    Live p base s z (skipped t x) pc2 off m k := by
  refine ⟨pos,h.sp.skip,h.bp.skip,h.rem.skip,?_,h.keep.same rfl⟩
  repeat apply Native.initialized_put
  exact h.init

theorem keySame (e : Entry p base s perm) (frame : Frame s t (writes p s)) :
    collect (view p t).byteAt (key s) 32 = collect (view p s).byteAt (key s) 32 := by
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (view_agrees frame _ (e.keySep i (List.mem_range.mp hi)))

theorem endian (p : Placement) (s : RAMMachine) : LittleEndian (rd p s) (view p s).byteAt :=
  fun a i hi => mapped_octet _ a i hi

theorem resumed {body} (e : Entry p base s perm) (hd : Head p base s off n z)
    (g : Entered p base s z t) (h : HashRun p base s t body u) :
    Live p base s z u 96 off n 0 ∧ HasWord u 18 (cursor s off) := by
  obtain ⟨_,_,pc,sp,saved,init,frame,out⟩ := h
  refine ⟨⟨⟨pc,g.frame.1.trans frame.1,?_⟩,sp,?_,?_,init,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    exact (frame.2 _ (fun hit => hi (.inr (.inl hit)))).trans (g.frame.2 _ hi)
  · exact (hasSaved (i:=10) (by decide)).mpr ((saved 10 (by decide) (by decide)).trans
      ((hasSaved (i:=10) (by decide)).mp g.bp))
  · have rem := g.rem
    simp only [reg,hd.rem,Option.getD_some] at rem
    exact (hasSaved (i:=4) (by decide)).mpr ((saved 4 (by decide) (by decide)).trans
      ((hasSaved (i:=4) (by decide)).mp rem))
  · intro i hi
    refine Eq.trans ?_ (g.slots _ hi)
    apply mapped_agrees
    intro j hj
    apply view_agrees frame
    unfold slot
    rw [addOffset]
    exact e.outerSep _ (by omega) (by omega)
  · refine Eq.trans ?_ g.count
    apply mapped_agrees
    intro j hj
    exact view_agrees frame _ (e.counterSep j hj).2.1
  · rw [out,g.packed.digest (endian _ _) (endian _ _),keySame e hd.frame]
    rfl
  · intro i hi
    have bound : i < size s := by have := hd.extent;omega
    exact (view_agrees frame _ (e.dstSep _ bound).2.1).trans (g.dstSame _ bound)
  · intro i hi;omega
  · have cur := g.cur
    simp only [reg,hd.cur,Option.getD_some] at cur
    exact (hasSaved (i:=3) (by decide)).mpr ((saved 3 (by decide) (by decide)).trans
      ((hasSaved (i:=3) (by decide)).mp cur))

end Quic.Random.RISCV64
