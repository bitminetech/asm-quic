import Proofs.QuicStreamTellRISCV64Compact

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem inst372 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 372).run s = .ok (.RTYPE (rr 22,rr 6,rr 6,.SUB)) s := by
  change (encdec_backwards 0x41630333).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst376 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 376).run s = .ok (.STORE (16,rr 6,rr 20,8)) s := by
  change (encdec_backwards 0x006a3823).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst380 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 380).run s = .ok (.LOAD (8,rr 20,rr 5,false,8)) s := by
  change (encdec_backwards 0x008a3283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst384 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 384).run s = .ok (.C_ADD (rr 5,rr 22)) s := by
  change (encdec_compressed_backwards 0x92da).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst386 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 386).run s = .ok (.STORE (8,rr 5,rr 20,8)) s := by
  change (encdec_backwards 0x005a3423).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst390 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 390).run s = .ok (.ITYPE (24,rr 20,rr 10,.ADDI)) s := by
  change (encdec_backwards 0x018a0513).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst394 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 394).run s = .ok (.RTYPE (rr 22,rr 10,rr 11,.ADD)) s := by
  change (encdec_backwards 0x016505b3).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst398 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 398).run s = .ok (.C_MV (rr 12,rr 6)) s := by
  change (encdec_compressed_backwards 0x861a).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst416 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 416).run s = .ok (.C_J (223)) s := by
  change (encdec_compressed_backwards 0xaa7d).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load)
open Quic.RISCV64.WordRAM
variable {origin : RAMMachine}

theorem subReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SUB).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x - y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_sub {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SUB)) :
    let t := regStep load.actualEntry off s dst (x - y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (origin := origin) (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact subReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

end Quic.StreamTell.RISCV64
