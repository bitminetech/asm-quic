import Proofs.QuicRefAckedRISCV64MarkCode
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l}

theorem MarkStart.admit (h : MarkStart a s) (e : Loaded l a) (u : FindEnv a d) (z : MarkEnv a d)
    (f : FlagSlot (buffers a) (answer a)) :
    ∃ c : StreamResetAcked.RISCV64.Context, c.p = markCall a (d.load .reset) s ∧
      c.mapping = mapping a s ∧ c.stack = frame (buffers a) ∧
      StreamResetAcked.RISCV64.LoadedEntry (d.load .reset) (markState c s) := by
  let p := buffers a
  let o := markCall a (d.load .reset) s
  have b := bound_calls e d
  have g := e.geometry
  have flags : o.flags = flagsPtr p (answer a) := h.ptr
  have scope := h.scope f
  obtain ⟨status,mode,st,priv,tr⟩ := e.translation s h.fixed
  refine ⟨⟨o,mapping a s,a.footprint,?_,?_,?_,?_,frame p,h.sp,g.frame_align e.stackAligned,?_,
    ?_,?_,?_,(e.live _ h.fixed).1,⟨status,st,priv⟩,?_,?_,?_,z.physical _ scope.2,z.valid,
    fun _ _ => trivial,fun _ _ => trivial,?_,?_,z.fetch s h.fixed,?_,rfl,fun _ hold => h.word e f hold⟩,
    rfl,rfl,rfl,?_⟩
  · intro i hi
    have no := e.writesApart _ _ scope.2 i hi
    rw [e.writeLinear _ _ scope.2 i hi] at no
    exact no
  · exact h.pc.trans (congrArg some (destination b .reset).symm)
  · rw [flags];exact h.flags
  · exact h.link.trans (congrArg some (continuation_eq b .reset).symm)
  · change Sail.BitVec.access (continuation (d.load .reset)) 0 = 0#1
    rw [b.ret,buffer_entry e]
    exact address_aligned e _ (by decide)
  · exact (h.fixed.1 .misa (by unfold volatileReg;decide)).symm.trans u.misa
  · exact (h.fixed.1 .senvcfg (by unfold volatileReg;decide)).symm.trans u.supervisor
  · exact (h.fixed.1 .menvcfg (by unfold volatileReg;decide)).symm.trans u.machine
  · exact fun t agree => ⟨mode,(u.ordinary s h.fixed).userMode s t mode agree tr⟩
  · rw [flags];exact f.aligned
  · rw [flags];exact f.valid g
  · rw [flags]
    intro i j hi hj eq
    have hit := offset_in g.stateValid f.area hi
    rw [eq] at hit
    exact z.state _ hit (offset_in z.valid (show inside (markCode (d.load .reset)) o.pc 16 from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)
  · intro i hi
    have ev := (by decide +kernel : ∀ j ∈ StreamResetAcked.RISCV64.offsets, j%2=0) i hi
    have al : o.pc.toNat % 4 = 0 := mark_aligned e d
    apply halfword_aligned_of_toNat
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro t agree same
    obtain ⟨trans,read,transform,_⟩ := e.loads t (CallFrame.extend h.fixed agree) _ _ scope.1
    rw [h.snapshot e f same] at read
    exact ⟨transform,trans,read⟩
  · refine ⟨rfl,rfl,mark_aligned e d,rfl,2,d.reset_linked,b.reset_extent,fun _ _ => trivial,?_⟩
    change (Region.mk (reg s .x10) 8).Disjoint ⟨(d.load .reset).actualCall,4+2⟩
    rw [h.ptr];exact f.protected g b

end Quic.RefAcked.RISCV64
