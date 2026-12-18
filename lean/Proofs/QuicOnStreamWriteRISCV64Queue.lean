import Proofs.QuicOnStreamWriteRISCV64Span

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def queueLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 90, 4, [(.read,streamPtr p x + 88,8)]⟩,
   ⟨p.entry + 94, 4, []⟩,
   ⟨p.entry + 98, 2, []⟩,
   ⟨p.entry + 100, 4, [(.read,p.state + 144,8)]⟩,
   ⟨p.entry + 104, 4, []⟩]

theorem queue_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 90)) (nz : a.x.offset ≠ 0) (live : Live a s)
    (prior : HasWord s 5 (BitVec.ofNat 64 a.x.written)) :
    ∃ t, Runs a (queueLog a.b a.x) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry (if queueFull a.x then 202 else 108)) ∧ Live a t := by
  have agree := c.view.transfer e.geometry e.input
  obtain ⟨hit,align,read⟩ := agree.base e.geometry nz
  have fit := subvalid e.geometry.state hit
  obtain ⟨here,al,atLimit⟩ := agree.limit e.geometry
  have bound := subvalid e.geometry.state here
  have p32 := c.atPC e (off := 90) pc
  have r32 := one_load8 e p32 (by decide) (src := 18) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ live.ptr 88 rfl (streamPtr a.b a.x + 88) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inl hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r32
  rw [mappedWord (a := a) (s := s) fit (show bytes a s = bytes a s from rfl),read] at r32
  let u33 := regStep load.actualEntry 90 s 6 (BitVec.ofNat 64 a.x.base)
  have p33 : At (a := a) load u33 94 := r32.2
  have v33 : HasWord u33 6 (BitVec.ofNat 64 a.x.base) := word_set (validReg _ (by decide)) _
  have r33 := one_sub e p33 (by decide) (lhs := 5) (rhs := 6) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (prior.regKeep (by decide)) v33 rfl
  let u34 := regStep load.actualEntry 94 u33 5 (BitVec.ofNat 64 a.x.written - BitVec.ofNat 64 a.x.base)
  have p34 : At (a := a) load u34 98 := r33.2
  have v34 : HasWord u34 5 (BitVec.ofNat 64 a.x.written - BitVec.ofNat 64 a.x.base) := word_set (validReg _ (by decide)) _
  have r34 := one_add e p34 (by decide) (lhs := 5) (rhs := 22) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v34 ((live.count.regKeep (by decide)).regKeep (by decide)) rfl
  let u35 := regStep load.actualEntry 98 u34 5 (BitVec.ofNat 64 a.x.written - BitVec.ofNat 64 a.x.base + BitVec.ofNat 64 a.x.count)
  have p35 : At (a := a) load u35 100 := r34.2
  have v35 : HasWord u35 5 (BitVec.ofNat 64 a.x.written - BitVec.ofNat 64 a.x.base + BitVec.ofNat 64 a.x.count) := word_set (validReg _ (by decide)) _
  have r35 := one_load8 e p35 (by decide) (src := 9) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 144 rfl (a.b.state + 144) rfl
    ⟨.inr (.inr rfl),al,(.inr (.inl here))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r35
  rw [mappedWord (a := a) (s := u35) bound (show bytes a u35 = bytes a s from rfl),atLimit] at r35
  let u36 := regStep load.actualEntry 100 u35 6 (BitVec.ofNat 64 a.x.limit)
  have p36 : At (a := a) load u36 104 := r35.2
  have v36 : HasWord u36 6 (BitVec.ofNat 64 a.x.limit) := word_set (validReg _ (by decide)) _
  have br := one_bltu e p36 (by decide) (lhs := 6) (rhs := 5) (target := 202)
    98 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) v36 (v35.regKeep (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [decide_eq_true_eq] at br
  have loc : reg s .x18 = streamPtr a.b a.x := by
    have ptr : s.regs.get? .x18 = some (streamPtr a.b a.x) := live.ptr
    simp [reg,ptr]
  have st : reg u35 .x9 = a.b.state := reg9 (((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  unfold queueFull queueLog
  by_cases h : (BitVec.ofNat 64 a.x.limit).toNat < (BitVec.ofNat 64 a.x.written - BitVec.ofNat 64 a.x.base + BitVec.ofNat 64 a.x.count).toNat
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 104 u36 (address load.actualEntry 202)
    have atV : At (a := a) load v 202 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps ((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((c.event.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      ⟨jump_keeps ((((live.ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((((live.count.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩⟩
    · have run := (((r32.1.append r33.1).append r34.1).append r35.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,loc,st] at run
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 104 u36
    have atV : At (a := a) load v 108 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps ((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps ((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps ((((c.event.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      ⟨skip_keeps ((((live.ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((((live.count.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩⟩
    · have run := (((r32.1.append r33.1).append r34.1).append r35.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,loc,st] at run
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

end Quic.OnStreamWrite.RISCV64
