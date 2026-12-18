import Proofs.QuicPeerStreamRISCV64Gate

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem head_address (a : Invocation) :
    a.b.state + BitVec.ofNat 64 a.input.layout.base.conn + 2184 = streamHead a.b a.input.layout := by
  unfold streamHead StreamFree.Layout.root
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem result_address (a : Invocation) :
    frameBase (buffers a) + 120 = a.b.lookupOut .linuxRV := by
  unfold Buffers.lookupOut
  rw [← local_address a,BitVec.add_assoc]
  rfl

def argsLog (p : Buffers) : List Event :=
  [⟨p.entry + 54, 4, []⟩,
   ⟨p.entry + 58, 2, []⟩,
   ⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 64, 4, []⟩,
   ⟨p.entry + 66, 2, []⟩]

theorem args (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 54))
    (state : HasWord s 10 (a.b.state)) (req : HasWord s 11 (a.b.request))
    (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)) :
    ∃ t, Runs a (argsLog (buffers a)) s t ∧ Control a (original a) t ∧
      bytes a t = bytes a s ∧ t.regs.get? .PC = some (address (buffers a).entry 68) ∧
      HasWord t 10 (a.b.state) ∧ HasWord t 11 (streamHead a.b a.input.layout) ∧
      HasWord t 12 (a.b.request + 8) ∧ HasWord t 13 (a.b.lookupOut .linuxRV) ∧
      HasWord t 18 (BitVec.ofNat 64 a.input.id.val) := by
  have p23 := c.atPC e (off := 54) pc
  have r23 := one_addi e p23 (by decide) (src := 11) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ req 8 rfl
  let u24 := regStep load.actualEntry 54 s 12 (a.b.request + 8)
  have p24 : At (a := a) load u24 58 := r23.2
  have v24 : HasWord u24 12 (a.b.request + 8) := word_set (validReg _ (by decide)) _
  have r24 := one_reg e p24 (by decide) (n := 11) (validReg _ (by decide)) 4096 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) (by rfl)
  let u25 := regStep load.actualEntry 58 u24 11 (4096)
  have p25 : At (a := a) load u25 60 := r24.2
  have v25 : HasWord u25 11 (4096) := word_set (validReg _ (by decide)) _
  have r25 := one_addi e p25 (by decide) (src := 11) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v25 (-1912) rfl
  let u26 := regStep load.actualEntry 60 u25 11 (2184)
  have p26 : At (a := a) load u26 64 := r25.2
  have v26 : HasWord u26 11 (2184) := word_set (validReg _ (by decide)) _
  have r26 := one_add e p26 (by decide) (lhs := 11) (rhs := 9) (dst := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v26 (((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl
  let u27 := regStep load.actualEntry 64 u26 11 (2184 + (a.b.state + BitVec.ofNat 64 a.input.layout.base.conn))
  have p27 : At (a := a) load u27 66 := r26.2
  have v27 : HasWord u27 11 (2184 + (a.b.state + BitVec.ofNat 64 a.input.layout.base.conn)) := word_set (validReg _ (by decide)) _
  have r27 := one_addi e p27 (by decide) (src := 2) (dst := 13)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 120 rfl
  let u28 := regStep load.actualEntry 66 u27 13 (frameBase (buffers a) + 120)
  have p28 : At (a := a) load u28 68 := r27.2
  have v28 : HasWord u28 13 (frameBase (buffers a) + 120) := word_set (validReg _ (by decide)) _
  rw [BitVec.add_comm,head_address a] at v27
  rw [result_address a] at v28
  refine ⟨u28,?_,⟨c.frame.mem p28.frame rfl,c.view,c.spill,
    (((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),(((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),(((((c.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),(((((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),c.owner⟩,
    rfl,?_,(((((state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),(v27.regKeep (by decide)),((((v24.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),v28,(((((id.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩
  · have run := ((((r23.1.append r24.1).append r25.1).append r26.1).append r27.1)
    simp only [observe,e.width,List.cons_append,List.nil_append] at run
    unfold argsLog
    rw [e.entry]
    exact run
  · rw [e.entry]; exact p28.pc

end Quic.PeerStream.RISCV64
