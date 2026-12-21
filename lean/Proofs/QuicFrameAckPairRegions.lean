import Proofs.QuicFrameAckPairLink

namespace Quic.FrameAck.Registered.PairCall

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.V2.Registered (Public Lease Owned frameSize inputRegions)
open Quic.Vget (relativeAddress AlignedExtent)

def stack (p : Profile) (b : Buffers) : Region :=
  ⟨childSP p b - BitVec.ofNat 64 (frameSize p),frameSize p + p.stack⟩

def output (p : Profile) (b : Buffers) : Region := ⟨arg p b 24,24⟩

def loan (p : Profile) (b : Buffers) (exec : Address → Prop) : Lease :=
  ⟨(b.scratch p).Contains,(b.scratch p).Contains,(b.scratch p).Contains,exec,[]⟩

structure Layout (p : Profile) (b : Buffers) (key : Public) : Prop where
  sp : key.stack = childSP p b
  src : key.wire = b.slot p
  count : key.count = arg p b 16
  out : key.out = arg p b 24
  bound : key.extent.toNat ≤ 16

variable {p : Profile} {b : Buffers} {k : Public} {i n : Nat}

theorem room (g : Geometry p b) : frameSize p ≤ (childSP p b).toNat := by
  have bound := g.below
  have fp := g.fp_nat
  have sp := g.childEnd
  have cap : frameSize p + p.stack ≤ depth p := by cases p <;> decide +kernel
  unfold writable at bound
  omega

theorem stackPos (g : Geometry p b) :
    (stack p b).base.toNat + (stack p b).size = (b.fp p).toNat := by
  have lo := room g
  have small : frameSize p < 2^64 := by cases p <;> decide
  have endPos := g.childEnd
  have exactPos : (stack p b).base.toNat + frameSize p = (childSP p b).toNat := by
    have sub : (stack p b).base = childSP p b - BitVec.ofNat 64 (frameSize p) := rfl
    rw [sub,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small];exact lo),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    omega
  change _ + (frameSize p + p.stack) = _
  omega

theorem stackHit (g : Geometry p b) :
    inside (b.scratch p) (stack p b).base (stack p b).size := by
  have bound := g.below
  have base := g.stack_nat
  have fp := g.fp_nat
  have sp := stackPos g
  have cap : (stack p b).size ≤ depth p := by change frameSize p + p.stack ≤ depth p;cases p <;> decide +kernel
  unfold writable at bound base
  change (b.stackBase p).toNat ≤ _ ∧ _ ≤ (b.stackBase p).toNat + (frame p + depth p)
  omega

theorem stackValid (g : Geometry p b) : (stack p b).Valid := subvalid g.scratch (stackHit g)

theorem stackBefore (g : Geometry p b) :
    (stack p b).Disjoint (b.locals p) := by
  intro v h l
  have pos := stackPos g
  simp only [Region.Contains,Buffers.locals] at h l
  omega

theorem outputHit (g : Geometry p b) : inside (b.scratch p) (output p b).base 24 :=
  (g.slot_part (i := 24) (by decide) (by decide)).1

theorem outputValid (g : Geometry p b) : (output p b).Valid := subvalid g.scratch (outputHit g)

theorem separated (g : Geometry p b) : (stack p b).Disjoint (output p b) := by
  have hit : inside (b.locals p) (arg p b 24) 24 := by
    rw [arg_eq]
    exact inside_offset g.frameValid (d := sharedOffset p+24) (Geometry.sharedFit _ (by decide)) (by decide)
  exact fun v x y => stackBefore g v x (submem hit y)

theorem framePart (g : Geometry p b) (fit : i+n ≤ frameSize p) (pos : 0 < n) :
    inside (b.scratch p) (relativeAddress (stack p b).base i) n ∧
    (relativeAddress (stack p b).base i).toNat = (stack p b).base.toNat + i := by
  have ok : i+n ≤ (stack p b).size := Nat.le_trans fit (Nat.le_add_right _ _)
  exact ⟨subinside (stackHit g) (inside_offset (stackValid g) ok pos),
    offset_nat (stackValid g) ok pos⟩

theorem frameAlign (g : Geometry p b) : (stack p b).base.toNat % 16 = p.stack := by
  have endPos := stackPos g
  have al := g.fp_aligned
  cases p <;> simp only [stack,frameSize,Put24.Contract.Profile.stack] at * <;> omega

theorem Layout.frameEq (h : Layout p b k) : V2.Registered.frame p k = stack p b := by
  unfold V2.Registered.frame stack
  rw [h.sp]

theorem Layout.inputs (h : Layout p b k) (g : Geometry p b)
    {r : Region} (mem : r ∈ inputRegions k) :
    r.Valid ∧ r.base.toNat % 8 = 0 ∧ r.Disjoint (stack p b) ∧
      r.Disjoint (output p b) ∧ inside (b.scratch p) r.base r.size := by
  have len := h.bound
  have pos := g.slot_nat
  have endPos := stackPos g
  have aligned := g.slot_aligned
  have cap : (b.slot p).toNat + 64 ≤ 2^64 := g.slotValid
  have cnt := g.argNat (i := 16) (by decide)
  have dst := g.argNat (i := 24) (by decide)
  simp only [inputRegions,h.count,h.src,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · refine ⟨by change (arg p b 16).toNat+8 ≤ 2^64;omega,by change (arg p b 16).toNat%8 = 0;omega,
      ?_,?_,(g.slot_part (i := 16) (n := 8) (by decide) (by decide)).1⟩
    all_goals intro v x y; simp only [Region.Contains,output] at x y;omega
  · refine ⟨by change (b.slot p).toNat+k.extent.toNat ≤ 2^64;omega,by change (b.slot p).toNat%8 = 0;omega,
      ?_,?_,subinside g.slotWritable (by simp only [inside];omega)⟩
    all_goals intro v x y; simp only [Region.Contains,output] at x y;omega

theorem Layout.owned (h : Layout p b k) (g : Geometry p b) (exec : Address → Prop) :
    Owned p k (loan p b exec) := by
  have cap : (b.slot p).toNat+64 ≤ 2^64 := g.slotValid
  have len := h.bound
  refine ⟨by rw [h.src];omega,by rw [h.sp];exact room g,by rw [h.frameEq];exact stackValid g,
    by rw [h.out];exact outputValid g,by rw [h.out,h.frameEq];exact separated g,?_,?_,?_,by simp [loan]⟩
  · rw [h.out,arg_eq]
    exact g.sharedAligned (by decide) (by decide)
  · intro r mem
    rw [h.frameEq,h.out]
    obtain ⟨valid,al,sep,out,hit⟩ := h.inputs g mem
    exact ⟨valid,al,sep,out,fun _ hx => ⟨submem hit hx,submem hit hx⟩⟩
  · rw [h.frameEq,h.out]
    intro r mem v hv
    have insideStack : (b.scratch p).Contains v := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact submem (stackHit g) hv
      · exact submem (outputHit g) hv
    exact ⟨insideStack,insideStack⟩

end Quic.FrameAck.Registered.PairCall
