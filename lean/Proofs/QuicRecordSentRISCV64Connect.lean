import Proofs.QuicRecordSentRequest
import Proofs.QuicRecordSentRISCV64Logic

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Control (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (frameBase (buffers a))
  state : HasWord s 9 ((buffers a).state)
  request : HasWord s 18 ((buffers a).request)
  conn : HasWord s 19 (a.b.conn a.x)

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) (e : Loaded load a) {off : Nat}
    (pc : s.regs.get? .PC = some (address (buffers a).entry off)) : At (a := a) load s off :=
  ⟨by rwa [← e.entry], c.frame.1⟩

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 30, 2, []⟩,
   ⟨p.entry + 32, 4, [(.read,p.request,8)]⟩,
   ⟨p.entry + 36, 4, []⟩,
   ⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 42, 2, []⟩,
   ⟨p.entry + 44, 4, []⟩,
   ⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 50, 2, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 13 28) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 52) ∧
      HasWord t 10 (a.b.conn a.x) ∧
      HasWord t 11 (a.b.conn a.x + 2216) ∧
      HasWord t 12 (frameBase a.b + 112) := by
  obtain ⟨view,spill⟩ := c.saving.done
  have input := e.geometry.zeroWord
  have fit : a.b.request.toNat + 8 ≤ 2^64 := subvalid e.geometry.event input.hit
  have read : wordAt (bytes a s) a.b.request = BitVec.ofNat 64 a.x.conn :=
    input.read e.geometry e.input (fun v h => view v (.inl h))
  have p14 : At (a := a) load s 28 := ⟨by rw [← e.entry]; exact c.pc,c.frame.1⟩
  have state : HasWord s 10 (buffers a).state := by
    change s.regs.get? .x10 = some (buffers a).state
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact e.state
  have req : HasWord s 11 (buffers a).request := by
    change s.regs.get? .x11 = some (buffers a).request
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact e.request
  have r14 := one_add e p14 (by decide) (lhs := 0) (rhs := 10) (dst := 9)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl state rfl
  dsimp only at r14
  rw [BitVec.zero_add] at r14
  let u15 := regStep load.actualEntry 28 s 9 ((buffers a).state)
  have p15 : At (a := a) load u15 30 := r14.2
  have v15 : HasWord u15 9 ((buffers a).state) := word_set (validReg _ (by decide)) _
  have r15 := one_add e p15 (by decide) (lhs := 0) (rhs := 11) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl (req.regKeep (by decide)) rfl
  dsimp only at r15
  rw [BitVec.zero_add] at r15
  let u16 := regStep load.actualEntry 30 u15 18 ((buffers a).request)
  have p16 : At (a := a) load u16 32 := r15.2
  have v16 : HasWord u16 18 ((buffers a).request) := word_set (validReg _ (by decide)) _
  have hit := input.hit
  have align := input.aligned
  have r16 := one_load8 e p16 (by decide) (src := 18) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ v16 0 rfl (a.b.request) (by change _ + 0#64 = _; rw [BitVec.add_zero])
    ⟨.inr (.inr rfl),align,(.inl hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r16
  rw [mappedWord (a := a) (s := u16) fit (show bytes a u16 = bytes a s from rfl),read] at r16
  let u17 := regStep load.actualEntry 32 u16 5 (BitVec.ofNat 64 a.x.conn)
  have p17 : At (a := a) load u17 36 := r16.2
  have v17 : HasWord u17 5 (BitVec.ofNat 64 a.x.conn) := word_set (validReg _ (by decide)) _
  have r17 := one_add e p17 (by decide) (lhs := 9) (rhs := 5) (dst := 19)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((v15.regKeep (by decide)).regKeep (by decide)) v17 rfl
  let u18 := regStep load.actualEntry 36 u17 19 (a.b.conn a.x)
  have p18 : At (a := a) load u18 40 := r17.2
  have v18 : HasWord u18 19 (a.b.conn a.x) := word_set (validReg _ (by decide)) _
  have r18 := one_add e p18 (by decide) (lhs := 0) (rhs := 19) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl v18 rfl
  dsimp only at r18
  rw [BitVec.zero_add] at r18
  let u19 := regStep load.actualEntry 40 u18 10 (a.b.conn a.x)
  have p19 : At (a := a) load u19 42 := r18.2
  have v19 : HasWord u19 10 (a.b.conn a.x) := word_set (validReg _ (by decide)) _
  have r19 := load_count_hi e p19
  let u20 := regStep load.actualEntry 42 u19 11 (4096)
  have p20 : At (a := a) load u20 44 := r19.2
  have v20 : HasWord u20 11 (4096) := word_set (validReg _ (by decide)) _
  have r20 := one_addi e p20 (by decide) (src := 11) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v20 (-1880) rfl
  let u21 := regStep load.actualEntry 44 u20 11 (2216)
  have p21 : At (a := a) load u21 48 := r20.2
  have v21 : HasWord u21 11 (2216) := word_set (validReg _ (by decide)) _
  have r21 := one_add e p21 (by decide) (lhs := 11) (rhs := 19) (dst := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v21 (((v18.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl
  rw [BitVec.add_comm 2216 (a.b.conn a.x)] at r21
  let u22 := regStep load.actualEntry 48 u21 11 (a.b.conn a.x + 2216)
  have p22 : At (a := a) load u22 50 := r21.2
  have v22 : HasWord u22 11 (a.b.conn a.x + 2216) := word_set (validReg _ (by decide)) _
  have r22 := one_addi e p22 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((((((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 112 rfl
  let u23 := regStep load.actualEntry 50 u22 12 (frameBase a.b + 112)
  have p23 : At (a := a) load u23 52 := r22.2
  have v23 : HasWord u23 12 (frameBase a.b + 112) := word_set (validReg _ (by decide)) _
  refine ⟨u23,?_,⟨c.frame.mem p23.frame rfl,view,spill,
      (((((((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
      ((((((((v15.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
      (((((((v16.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
      (((((v18.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,?_,((((v19.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),(v22.regKeep (by decide)),v23⟩
  · have run := ((((((((r14.1.append r15.1).append r16.1).append r17.1).append r18.1).append r19.1).append r20.1).append r21.1).append r22.1)
    simp only [observe,e.width,e.entry,reg18 v16,BitVec.add_zero,List.cons_append,List.nil_append] at run
    rw [connectLog,e.entry]
    exact run
  · rw [e.entry]; exact p23.pc

end Quic.RecordSent.RISCV64
