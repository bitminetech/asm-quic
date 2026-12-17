import Proofs.QuicStreamFreeRISCV64Begin
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {i j : Nat} {v : Address}

def Wanted (a : Invocation) (s : RAMMachine) := HasWord s 20 (BitVec.ofNat 64 a.input.layout.index)

def Candidate (s : RAMMachine) (i : Nat) := HasWord s 5 (BitVec.ofNat 64 i)

structure Staged (a : Invocation) (m : Bytes) (s : RAMMachine) (d : Nat) (v : Address) : Prop where
  control : Control a m s
  pc : s.regs.get? .PC = some (address (buffers a).entry d)
  arg : wordAt (bytes a s) (inputCell (buffers a)) = v

theorem Control.stage_mem (e : Loaded load a) (c : Control a m s)
    (mem : bytes a t = written (bytes a s) (inputCell (buffers a)) v) :
    View (buffers a) (bytes a t) m ∧
      Spill (saveBase (buffers a)) (saved a) (bytes a t) ∧
      wordAt (bytes a t) (inputCell (buffers a)) = v := by
  rw [mem]
  exact ⟨c.view.stack e.geometry (inputCell_fit e).read _,inputCell_store e c.spill _,wordWritten _ _ _⟩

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

theorem HasWord.skip {off n : Nat} {base : Address}
    (h : HasWord s n v) : HasWord (skipStep base off s) n v :=
  skip_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem HasWord.jump {off n : Nat} {base dest : Address}
    (h : HasWord s n v) : HasWord (jumpStep base off s dest) n v :=
  jump_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem valid_seek (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 160)) (valid : i < a.input.layout.streams)
    (x : Candidate s i) (wanted : Wanted a s) :
    ∃ t, Runs a ((seekLog (buffers a)).take 2) s t ∧ Control a m t ∧
      t.regs.get? .PC = some (address (buffers a).entry 166) ∧ Candidate t i ∧ Wanted a t := by
  have diff := ((a.input.arena e.geometry).index_word valid).2
  have p0 : At (a := a) load s 160 := c.atPC e pc
  have r0 := one_addi e p0 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0#64 rfl (-1) rfl
  rw [BitVec.zero_add] at r0
  let u := regStep load.actualEntry 160 s 6 (-1)
  have p1 : At (a := a) load u 162 := r0.2
  have y : HasWord u 6 (-1) := word_set (validReg _ (by decide)) _
  unfold Candidate at x
  unfold Wanted at wanted
  have z : HasWord u 5 (BitVec.ofNat 64 i) := x.regKeep (by decide)
  have r1 := one_branch e p1 (by decide) (target := 202) (lhs := 5) (rhs := 6)
    .eq 40 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) z y
    rfl (by unfold address; rw [BitVec.add_assoc]; rfl) (by decide)
  have skip : Quic.HeapFree.RISCV64.Condition.holds .eq (BitVec.ofNat 64 i) (-1) = false :=
    decide_eq_false diff
  dsimp only at r1
  rw [skip] at r1
  let t := skipStep load.actualEntry 162 u
  have p2 : At (a := a) load t 166 := r1.2
  refine ⟨t,?_,c.transport p2.frame rfl
    (c.sp.regKeep (by decide)).skip (c.state.regKeep (by decide)).skip
    (c.stream.regKeep (by decide)).skip (c.conn.regKeep (by decide)).skip,
    by rw [e.entry]; exact p2.pc,z.skip,(wanted.regKeep (by decide)).skip⟩
  have run := r0.1.append r1.1
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  unfold seekLog
  rw [e.entry]
  exact run

end Quic.StreamFree.RISCV64
