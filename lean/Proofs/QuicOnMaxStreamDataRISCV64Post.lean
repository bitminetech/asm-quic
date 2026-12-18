import Proofs.QuicOnMaxStreamDataRISCV64Test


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

def raiseLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 42, 2, [(.read,loc,8)]⟩,
   ⟨p.entry + 44, 4, []⟩,
   ⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 56, 4, []⟩,
   ⟨p.entry + 58, 2, []⟩,
   ⟨p.entry + 60, 4, [(.write,loc,8)]⟩]

structure Updated (a : Invocation) (s : RAMMachine) : Prop where
  base : Epilogue a (bytes a s) s
  pc : s.regs.get? .PC = some (address (buffers a).entry 62)
  status : HasWord s 10 0
  arena : PeerStream.Registered.Agree a.b.extent (view (bytes a s) a.b.state) (expected a.input).arena
  code : wordAt (bytes a s) a.b.output = BitVec.ofNat 64 (expected a.input).error
  offset : wordAt (bytes a s) (a.b.output+8) = BitVec.ofNat 64 (expected a.input).offset

theorem bypass (h : Resolved a s) (r : Tested a s 62) (z : (resolved a.input).offset = 0) :
    Updated a s := by
  have eq : expected a.input = result a := by
    change increase (resolved a.input) a.input.maximum = resolved a.input
    rw [increase,if_pos z]
  refine ⟨r.base,r.pc,r.status,?_,?_,?_⟩ <;> rw [eq]
  · exact h.arena
  · exact h.code
  · exact h.offset

theorem stored (e : Loaded load a) (h : Resolved a s)
    (nz : (resolved a.input).offset ≠ 0)
    (spill : Spill (saveBase (buffers a)) (saved a) (bytes a s))
    (store : bytes a t = written (bytes a s) (location a.input) (chosen a.input)) :
    Spill (saveBase (buffers a)) (saved a) (bytes a t) ∧
    PeerStream.Registered.Agree a.b.extent (view (bytes a t) a.b.state) (expected a.input).arena ∧
    wordAt (bytes a t) a.b.output = BitVec.ofNat 64 (expected a.input).error ∧
    wordAt (bytes a t) (a.b.output+8) = BitVec.ofNat 64 (expected a.input).offset := by
  have g := e.geometry
  have f := field a.input g nz
  have same := unchanged (resolved a.input) a.input.maximum
  rw [store]
  refine ⟨?_,after a.input f nz h.arena,?_,?_⟩
  · intro j hj
    exact (arena_preserves f.scope (g.stateApart (by simp)) (save_cell e j hj).read _ _).trans (spill j hj)
  · exact (arena_preserves f.scope (g.stateApart List.mem_cons_self) g.answerWords.1 _ _).trans
      (h.code.trans (congrArg (BitVec.ofNat 64) same.1.symm))
  · exact (arena_preserves f.scope (g.stateApart List.mem_cons_self) g.answerWords.2.1 _ _).trans
      (h.offset.trans (congrArg (BitVec.ofNat 64) same.2.symm))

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
  unfold executeLeaf
  rw [encoding]
  exact subReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)


theorem xorReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .XOR).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x ^^^ y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_xor {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .XOR)) :
    let t := regStep load.actualEntry off s dst (x ^^^ y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact xorReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)


theorem andReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .AND).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x &&& y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_and {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .AND)) :
    let t := regStep load.actualEntry off s dst (x &&& y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact andReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)


theorem sltuReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SLTU).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (if x < y then 1 else 0))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  have eq : zero_extend (m := 64) (bool_to_bit (zopz0zI_u x y)) = (if x < y then (1 : Address) else 0) := by
    have cmp : zopz0zI_u x y = decide (x < y) := by
      change zopz0zI_u x y = decide (x.toNat < y.toNat)
      simp [zopz0zI_u,Sail.BitVec.toNatInt]
    rw [cmp]; split <;> rename_i e <;> simp only [e,decide_true,decide_false] <;> rfl
  rw [eq]
  rfl

theorem one_sltu {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SLTU)) :
    let t := regStep load.actualEntry off s dst (if x < y then 1 else 0)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact sltuReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)


theorem maximum (x y : Address) :
    x ^^^ ((x ^^^ y) &&& (0 - (if x < y then 1 else 0))) = (if x < y then y else x) := by
  split
  · rw [show (0 : Address)-1 = BitVec.allOnes 64 by decide, BitVec.and_allOnes,
      ← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  · simp

theorem reg11 {v : Address} (h : HasWord s 11 v) : reg s .x11 = v := by
  change s.regs.get? .x11 = some v at h
  simp [reg,h]

end Quic.OnMaxStreamData.RISCV64
