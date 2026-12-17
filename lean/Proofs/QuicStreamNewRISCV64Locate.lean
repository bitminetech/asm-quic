import Proofs.QuicStreamNewRISCV64StreamIndexRun
import Proofs.QuicStreamNewRISCV64ConnIndexRun

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def pointerLog (p : Buffers) : List Event :=
  [⟨p.entry + 62, 2, [(.read, p.offset, 8)]⟩,
   ⟨p.entry + 64, 4, []⟩,
   ⟨p.entry + 66, 2, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 68, 4, []⟩,
   ⟨p.entry + 70, 4, []⟩]

theorem subReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SUB).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x-y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_sub {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SUB)) :
    let t := regStep load.actualEntry off s dst (x-y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  exact subReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

structure Located (a : Invocation) (s : RAMMachine) (i : Nat) : Prop where
  control : Control a (reserve a.input.layout (original a) i) s
  pc : s.regs.get? .PC = some (address (buffers a).entry 74)
  req : HasWord s 8 ((buffers a).offset)
  conn : HasWord s 9 (ptr (buffers a) a.input.layout.base.conn)
  slot : HasWord s 20 (ptr (buffers a) (a.input.layout.base.slot i))
  offset : HasWord s 5 (BitVec.ofNat 64 a.input.layout.base.conn)

theorem locate (e : Loaded load a) {i : Nat} (k : Chosen a s i) :
    ∃ t, Runs a (pointerLog (buffers a)) s t ∧ Located a t i := by
  let c := k.control
  have out := outputCell_fit e
  have p26 := c.atPC e (off := 62) k.pc
  have r26 := one_load8 e p26 (by decide) (src := 8) (dst := 9)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ k.req 0 rfl
    (buffers a).offset (by change _ + 0#64 = _; rw [BitVec.add_zero])
    ⟨.inr rfl,e.geometry.aligned.2,.inr (.inl ⟨Nat.le_refl _,
      show (buffers a).offset.toNat + 8 ≤ (buffers a).offset.toNat + 24 by omega⟩)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r26
  rw [offset_input e c.frame] at r26
  let u27 := regStep load.actualEntry 62 s 9 (BitVec.ofNat 64 a.input.layout.base.conn)
  have p27 : At (a := a) load u27 64 := r26.2
  have v27 : HasWord u27 9 (BitVec.ofNat 64 a.input.layout.base.conn) := word_set (validReg _ (by decide)) _
  have st27 : HasWord u27 25 (buffers a).state := c.state.regKeep (by decide)
  have r27 := one_add e p27 (by decide) (lhs := 9) (rhs := 25) (dst := 9)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v27 st27 rfl
  dsimp only at r27
  rw [BitVec.add_comm (BitVec.ofNat 64 a.input.layout.base.conn)] at r27
  let u28 := regStep load.actualEntry 64 u27 9 (ptr (buffers a) a.input.layout.base.conn)
  have p28 : At (a := a) load u28 66 := r27.2
  have v28 : HasWord u28 9 (ptr (buffers a) a.input.layout.base.conn) := word_set (validReg _ (by decide)) _
  have sp28 : HasWord u28 2 (frameBase (buffers a)) := ((c.sp.regKeep (by decide)).regKeep (by decide))
  have read : mappedBytes (mapping a u28) (outputCell (buffers a)) 8 = BitVec.ofNat 64 (i * StreamAt.stride) :=
    (mappedWord (a := a) (s := u28) out.fit (show bytes a u28 = bytes a s from rfl)).trans k.output
  have r28 := one_load8 e p28 (by decide) (src := 2) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp28 120 rfl
    (outputCell (buffers a)) rfl ⟨.inr rfl,out.aligned,.inr (.inr out.read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r28
  rw [read] at r28
  let u29 := regStep load.actualEntry 66 u28 5 (BitVec.ofNat 64 (i * StreamAt.stride))
  have p29 : At (a := a) load u29 68 := r28.2
  have v29 : HasWord u29 5 (BitVec.ofNat 64 (i * StreamAt.stride)) := word_set (validReg _ (by decide)) _
  have base : HasWord u29 20 (ptr (buffers a) a.input.layout.base.table) := (((k.base.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have r29 := one_add e p29 (by decide) (lhs := 20) (rhs := 5) (dst := 20)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ base v29 rfl
  dsimp only at r29
  rw [ptr_add] at r29
  let u30 := regStep load.actualEntry 68 u29 20 (ptr (buffers a) (a.input.layout.base.slot i))
  have p30 : At (a := a) load u30 70 := r29.2
  have v30 : HasWord u30 20 (ptr (buffers a) (a.input.layout.base.slot i)) := word_set (validReg _ (by decide)) _
  have own : HasWord u30 9 (ptr (buffers a) a.input.layout.base.conn) := ((v28.regKeep (by decide)).regKeep (by decide))
  have st30 : HasWord u30 25 (buffers a).state := (((st27.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have r30 := one_sub e p30 (by decide) (lhs := 9) (rhs := 25) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ own st30 rfl
  dsimp only at r30
  rw [show ptr (buffers a) a.input.layout.base.conn - (buffers a).state = BitVec.ofNat 64 a.input.layout.base.conn by unfold ptr; bv_omega] at r30
  let u31 := regStep load.actualEntry 70 u30 5 (BitVec.ofNat 64 a.input.layout.base.conn)
  have p31 : At (a := a) load u31 74 := r30.2
  have v31 : HasWord u31 5 (BitVec.ofNat 64 a.input.layout.base.conn) := word_set (validReg _ (by decide)) _
  have path := ((((r26.1.append r27.1).append r28.1).append r29.1).append r30.1)
  refine ⟨u31,?_,⟨⟨c.frame.mem p31.frame rfl,c.view,c.spill,(((sp28.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),st30.regKeep (by decide)⟩,
    by rw [e.entry]; exact p31.pc,(((((k.req.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),own.regKeep (by decide),v30.regKeep (by decide),v31⟩⟩
  simp only [observe,e.width,reg8 k.req,reg2 sp28,List.cons_append,List.nil_append] at path
  rw [pointerLog,e.entry]
  exact path

end Quic.StreamNew.RISCV64
