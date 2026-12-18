import Proofs.QuicRecordSentAccounting
import Proofs.QuicRecordSentRISCV64Calls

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

set_option linter.unusedSimpArgs false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem one_andi {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ANDI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (.inl allow)
  unfold executeLeaf
  rw [encoding]
  simp only [run_bind,run_pure,execute_ITYPE,stage_reads _ _ _ _ known has]
  erw [xregWrite _ dst writes]
  rfl

def flightLog (p : Buffers) : List Event :=
  [⟨p.entry + 152, 4, []⟩,
   ⟨p.entry + 156, 4, []⟩]

theorem flightTest {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 152)) (flags : HasWord s 20 (BitVec.ofNat 64 a.x.flags)) :
    ∃ t, Runs a (flightLog a.b) s t ∧ Control a m t ∧
      t.regs.get? .PC = some (address (buffers a).entry (if a.x.inFlight then 160 else 182)) ∧ HasWord t 20 (BitVec.ofNat 64 a.x.flags) := by
  have p53 := c.atPC e (off := 152) pc
  have r53 := one_andi e p53 (by decide) (src := 20) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flags 4 rfl
  let u54 := regStep load.actualEntry 152 s 5 (BitVec.ofNat 64 a.x.flags &&& 4)
  have p54 : At (a := a) load u54 156 := r53.2
  have v54 : HasWord u54 5 (BitVec.ofNat 64 a.x.flags &&& 4) := word_set (validReg _ (by decide)) _
  have br := one_branch e p54 (by decide) (lhs := 5) (rhs := 0) (target := 182)
    .eq 26 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) v54 rfl rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flight_mask e.input.valid] at br
  cases test : a.x.inFlight with
  | false =>
    simp only [test,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] at br
    let v := jumpStep load.actualEntry 156 u54 (address load.actualEntry 182)
    have pv : At (a := a) load v 182 := br.2
    refine ⟨v,?_,⟨c.frame.mem pv.frame rfl,c.view,c.spill,
      jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.request.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.conn.regKeep (by decide)) (by decide) (by decide)⟩,?_,jump_keeps (flags.regKeep (by decide)) (by decide) (by decide)⟩
    · have path := r53.1.append br.1
      simp only [observe,e.width,List.cons_append,List.nil_append] at path
      rw [flightLog,e.located.entry]
      exact path
    · rw [e.entry]; exact pv.pc
  | true =>
    simp only [test,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] at br
    let v := skipStep load.actualEntry 156 u54
    have pv : At (a := a) load v 160 := br.2
    refine ⟨v,?_,⟨c.frame.mem pv.frame rfl,c.view,c.spill,
      skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.request.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.conn.regKeep (by decide)) (by decide) (by decide)⟩,?_,skip_keeps (flags.regKeep (by decide)) (by decide) (by decide)⟩
    · have path := r53.1.append br.1
      simp only [observe,e.width,List.cons_append,List.nil_append] at path
      rw [flightLog,e.located.entry]
      exact path
    · rw [e.entry]; exact pv.pc
def elicitLog (p : Buffers) : List Event :=
  [⟨p.entry + 182, 4, []⟩,
   ⟨p.entry + 186, 4, []⟩]

theorem elicitTest {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 182)) (flags : HasWord s 20 (BitVec.ofNat 64 a.x.flags)) :
    ∃ t, Runs a (elicitLog a.b) s t ∧ Control a m t ∧
      t.regs.get? .PC = some (address (buffers a).entry (if a.x.eliciting then 190 else 234)) ∧ HasWord t 20 (BitVec.ofNat 64 a.x.flags) := by
  have p61 := c.atPC e (off := 182) pc
  have r61 := one_andi e p61 (by decide) (src := 20) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flags 2 rfl
  let u62 := regStep load.actualEntry 182 s 5 (BitVec.ofNat 64 a.x.flags &&& 2)
  have p62 : At (a := a) load u62 186 := r61.2
  have v62 : HasWord u62 5 (BitVec.ofNat 64 a.x.flags &&& 2) := word_set (validReg _ (by decide)) _
  have br := one_branch e p62 (by decide) (lhs := 5) (rhs := 0) (target := 234)
    .eq 48 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) v62 rfl rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,elicit_mask e.input.valid] at br
  cases test : a.x.eliciting with
  | false =>
    simp only [test,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] at br
    let v := jumpStep load.actualEntry 186 u62 (address load.actualEntry 234)
    have pv : At (a := a) load v 234 := br.2
    refine ⟨v,?_,⟨c.frame.mem pv.frame rfl,c.view,c.spill,
      jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.request.regKeep (by decide)) (by decide) (by decide),jump_keeps (c.conn.regKeep (by decide)) (by decide) (by decide)⟩,?_,jump_keeps (flags.regKeep (by decide)) (by decide) (by decide)⟩
    · have path := r61.1.append br.1
      simp only [observe,e.width,List.cons_append,List.nil_append] at path
      rw [elicitLog,e.located.entry]
      exact path
    · rw [e.entry]; exact pv.pc
  | true =>
    simp only [test,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] at br
    let v := skipStep load.actualEntry 186 u62
    have pv : At (a := a) load v 190 := br.2
    refine ⟨v,?_,⟨c.frame.mem pv.frame rfl,c.view,c.spill,
      skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.request.regKeep (by decide)) (by decide) (by decide),skip_keeps (c.conn.regKeep (by decide)) (by decide) (by decide)⟩,?_,skip_keeps (flags.regKeep (by decide)) (by decide) (by decide)⟩
    · have path := r61.1.append br.1
      simp only [observe,e.width,List.cons_append,List.nil_append] at path
      rw [elicitLog,e.located.entry]
      exact path
    · rw [e.entry]; exact pv.pc

end Quic.RecordSent.RISCV64
