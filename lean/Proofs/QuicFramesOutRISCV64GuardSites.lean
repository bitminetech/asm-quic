import Proofs.QuicFramesOutRISCV64Branch
import Proofs.QuicFramesOutRISCV64Prepare

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (Condition)
variable {i j n : Nat}

variable {origin : RAMMachine}

theorem bltu_effect (s : RAMMachine) (pc target lhs rhs : Address) (imm : BitVec 13)
    (rs1 rs2 : regidx)
    (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s) (right : (rX_bits rs2).run s = .ok rhs s)
    (dest : pc + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rs2 rs1 .BLTU).run s = .ok (.Retire_Success ())
      (if decide (lhs.toNat < rhs.toNat) then put s .nextPC target else s) := by
  have jump := permit_jump s target aligned compressed
  have cmd : zopz0zI_u lhs rhs = decide (lhs.toNat < rhs.toNat) := by
    simp only [zopz0zI_u, Sail.BitVec.toNatInt]
    change decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = _
    simp
  by_cases h : lhs.toNat < rhs.toNat <;>
    simp [execute_BTYPE,run_bind,left,right,cmd,h,run_pure,run_read s .PC pc atPC,
      dest,jump,RETIRE_SUCCESS]

theorem one_bltu {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off target lhs rhs : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (imm : BitVec 13) (x y : Address)
    (lknown : ReadableReg lhs) (rknown : ReadableReg rhs) (lword : HasWord s lhs x) (rword : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .BTYPE (imm, r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs), .BLTU))
    (dest : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry target)
    (even : target % 2 = 0) :
    let t := if decide (x.toNat < y.toNat) then jumpStep load.actualEntry off s (address load.actualEntry target)
      else skipStep load.actualEntry off s
    let next := if decide (x.toNat < y.toNat) then target else off + instructionWidth off
    Runs a [observe (address load.actualEntry off) off s] s t ∧ At (origin := origin) (a := a) load t next := by
  let st := stage load.actualEntry off s
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  have compressed := (entry.controls st f).2.1
  have pc : st.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have effect := bltu_effect st _ _ _ _ imm _ _ pc
    (stage_reads _ _ lhs _ lknown lword) (stage_reads _ _ rhs _ rknown rword)
    dest (address_aligned entry target even) compressed
  by_cases taken : decide (x.toNat < y.toNat)
  · simp only [taken, if_true] at effect ⊢
    obtain ⟨ran, pc, fr⟩ := one_jump entry h site dec _ (by unfold executeLeaf; rw [encoding]; exact effect)
    exact ⟨ran, ⟨pc, fr⟩⟩
  · simp only [taken, if_false] at effect ⊢
    exact one_skip entry h site dec (by unfold executeLeaf; rw [encoding]; exact effect)

theorem andi (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ANDI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v &&& sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_andi {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ANDI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact andi _ imm _ dst v writes (stage_reads _ _ _ _ known has)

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
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .AND)) :
    let t := regStep load.actualEntry off s dst (x &&& y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact andReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

theorem inst206 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 206).run s = .ok (.LOAD (72,rr 9,rr 5,false,8)) s := by
  change (encdec_backwards 0x0484b283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst210 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 210).run s = .ok (.ITYPE (512,rr 5,rr 5,.ANDI)) s := by
  change (encdec_backwards 0x2002f293).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst214 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 214).run s = .ok (.BTYPE (756,rr 0,rr 5,.BEQ)) s := by
  change (encdec_backwards 0x2e028a63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst218 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 218).run s = .ok (.RTYPE (rr 19,rr 20,rr 5,.SUB)) s := by
  change (encdec_backwards 0x413a02b3).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst222 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 222).run s = .ok (.C_LI (24,rr 6)) s := by
  change (encdec_compressed_backwards 0x4361).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst224 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 224).run s = .ok (.BTYPE (746,rr 6,rr 5,.BLTU)) s := by
  change (encdec_backwards 0x2e62e563).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

end Quic.FramesOut.RISCV64
