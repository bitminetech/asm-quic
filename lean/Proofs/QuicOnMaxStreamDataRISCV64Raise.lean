import Proofs.QuicOnMaxStreamDataRISCV64Post


noncomputable section
namespace Quic.OnMaxStreamData.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem raise_credit (e : Loaded load a) (h : Resolved a s)
    (c : Tested a s 40) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (raiseLog (buffers a) (location a.input)) s t ∧ Updated a t := by
  have f := field a.input e.geometry nz
  have old := before a.input f (mem := bytes a s) h.arena
  have b := c.base
  let x := BitVec.ofNat 64 (previous a.input)
  let y := BitVec.ofNat 64 a.input.maximum.val
  let ptr := selected a.input + a.b.state
  have addr : ptr + 120 = location a.input := by unfold ptr location; rw [BitVec.add_comm (selected a.input)]
  have p0 := b.atPC e c.pc
  have r0 := one_add e p0 (by decide) (lhs := 11) (rhs := 9) (dst := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ c.slot c.state rfl
  let u1 := regStep load.actualEntry 40 s 11 ptr
  have p1 : At (a := a) load u1 42 := r0.2
  have v1 : HasWord u1 11 ptr := word_set (validReg _ (by decide)) _
  have r1 := one_load8 e p1 (by decide) (src := 11) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ v1 120 rfl (location a.input) addr
    ⟨.inr (.inr rfl),f.aligned,.inr (.inl f.scope)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r1
  have read : mappedBytes (mapping a u1) (location a.input) 8 = x :=
    (mappedWord (a := a) (s := u1) (m := bytes a s) f.fit rfl).trans old
  rw [read] at r1
  let u2 := regStep load.actualEntry 42 u1 12 x
  have p2 : At (a := a) load u2 44 := r1.2
  have v2 : HasWord u2 12 x := word_set (validReg _ (by decide)) _
  have r2 := one_sltu e p2 (by decide) (lhs := 12) (rhs := 19) (dst := 13)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v2 ((c.maximum.regKeep (by decide)).regKeep (by decide)) rfl
  let val3 := if x < y then (1 : Address) else 0
  let u3 := regStep load.actualEntry 44 u2 13 val3
  have p3 : At (a := a) load u3 48 := r2.2
  have v3 : HasWord u3 13 val3 := word_set (validReg _ (by decide)) _
  have r3 := one_sub e p3 (by decide) (lhs := 0) (rhs := 13) (dst := 13)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl v3 rfl
  let val4 := 0 - val3
  let u4 := regStep load.actualEntry 48 u3 13 val4
  have p4 : At (a := a) load u4 52 := r3.2
  have v4 : HasWord u4 13 val4 := word_set (validReg _ (by decide)) _
  have r4 := one_xor e p4 (by decide) (lhs := 12) (rhs := 19) (dst := 14)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((v2.regKeep (by decide)).regKeep (by decide)) ((((c.maximum.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl
  let val5 := x ^^^ y
  let u5 := regStep load.actualEntry 52 u4 14 val5
  have p5 : At (a := a) load u5 56 := r4.2
  have v5 : HasWord u5 14 val5 := word_set (validReg _ (by decide)) _
  have r5 := one_and e p5 (by decide) (lhs := 14) (rhs := 13) (dst := 14)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v5 (v4.regKeep (by decide)) rfl
  let val6 := val5 &&& val4
  let u6 := regStep load.actualEntry 56 u5 14 val6
  have p6 : At (a := a) load u6 58 := r5.2
  have v6 : HasWord u6 14 val6 := word_set (validReg _ (by decide)) _
  have r6 := one_xor e p6 (by decide) (lhs := 12) (rhs := 14) (dst := 12)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((((v2.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) v6 rfl
  let val7 := x ^^^ val6
  let u7 := regStep load.actualEntry 58 u6 12 val7
  have p7 : At (a := a) load u7 60 := r6.2
  have v7 : HasWord u7 12 val7 := word_set (validReg _ (by decide)) _
  have value : val7 = chosen a.input := (maximum x y).trans (select_credit a.input)
  have point : HasWord u7 11 ptr := ((((((v1.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have allowed : canWrite a.b (location a.input) 8 :=
    ⟨.inr (.inr rfl),f.aligned,.inr (.inl f.scope)⟩
  have r7 := one_store8 e p7 (by decide) (base := 11) (src := 12)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (chosen a.input) _ point (by rw [← value]; exact v7) 120 rfl addr allowed f.aligned
  let t := storeStep load.actualEntry 60 u7 (a.physical (location a.input)) 8
    ((chosen a.input).setWidth (8*8))
  have pt : At (a := a) load t 62 := r7.2
  have mem : bytes a t = written (bytes a s) (location a.input) (chosen a.input) := by
    exact store_bytes (s := s) e f.fit allowed (chosen a.input)
  have frame := b.frame.word pt.frame allowed mem
  obtain ⟨spill,same,code,offset⟩ := stored e h nz b.spill mem
  have path := (((((((r0.1.append r1.1).append r2.1).append r3.1).append r4.1).append r5.1).append r6.1).append r7.1)
  refine ⟨t,?_,⟨frame,fun _ _ => rfl,spill,(((((((b.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep⟩,
    ?_,(((((((c.status.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,same,code,offset⟩
  · have log : raiseLog (buffers a) (location a.input) =
      [observe (address load.actualEntry 40) 40 s,
       observe (address load.actualEntry 42) 42 u1,
       observe (address load.actualEntry 44) 44 u2,
       observe (address load.actualEntry 48) 48 u3,
       observe (address load.actualEntry 52) 52 u4,
       observe (address load.actualEntry 56) 56 u5,
       observe (address load.actualEntry 58) 58 u6,
       observe (address load.actualEntry 60) 60 u7] := by
      simp only [raiseLog,observe,e.entry,e.width,reg11 v1,reg11 point,addr]
      rfl
    rw [log]
    exact path
  · rw [e.entry]
    exact pt.pc

end Quic.OnMaxStreamData.RISCV64
