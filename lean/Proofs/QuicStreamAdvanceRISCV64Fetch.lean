import Expected.QuicStreamAdvanceRISCV64
import Proofs.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.StreamAdvance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def imageWord (off : Nat) : BitVec 32 := halfword (off+2) ++ halfword off
def instructionWidth (off : Nat) : Nat := if isRVC (halfword off) then 2 else 4
def executeLeaf (ins : instruction) := Quic.HeapFree.RISCV64.executeLeaf (expand ins)

theorem site_bound {off : Nat} (h : off ∈ rvSites) : off < 172 := by
  have checked : ∀ k ∈ rvSites, k < 172 := by decide +kernel
  exact checked off h

theorem site_even {off : Nat} (h : off ∈ rvSites) : off % 2 = 0 := by
  have checked : ∀ k ∈ rvSites, k % 2 = 0 := by decide +kernel
  exact checked off h

theorem fetch_at {load : Load .linuxRV} {a : Invocation} {s : RAMMachine} {off : Nat}
    (entry : Loaded load a) (frame : CallFrame a s)
    (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (load.actualEntry + BitVec.ofNat 64 off)) :
    (fetch ()).run s = .ok
      (if isRVC (halfword off) then .F_RVC (halfword off) else .F_Base (imageWord off)) s := by
  let address := load.actualEntry + BitVec.ofNat 64 off
  have even : address.toNat % 2 = 0 := by
    have aligned := entry.codeAligned.1
    have offAligned := site_even site
    simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨_, compressed, _⟩ := entry.live s frame
  have grant := entry.wrapperFetch s frame off site
  simpa only [imageWord] using fetch_from_mapping address (halfword off) (halfword (off+2))
    pc (halfword_aligned_of_toNat address even) compressed ⟨grant.word, grant.low, grant.upper⟩

theorem retire_at {load : Load .linuxRV} {a : Invocation} {s after : RAMMachine} {off : Nat}
    (entry : Loaded load a) (frame : CallFrame a s)
    (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (load.actualEntry + BitVec.ofNat 64 off))
    (ins : instruction) (next : Address)
    (decode :
      (if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
        else encdec_backwards (imageWord off)).run s = .ok ins s)
    (effect : (executeLeaf ins).run
      (put s .nextPC (load.actualEntry + BitVec.ofNat 64 off + BitVec.ofNat 64 (instructionWidth off))) =
        .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    retire.run s = .ok true (put after .PC next) := by
  have f := fetch_at entry frame site pc
  cases c : isRVC (halfword off)
  · simp only [c, Bool.false_eq_true, if_false] at f decode
    simp only [instructionWidth, c, Bool.false_eq_true, if_false] at effect
    exact retire_base executeLeaf _ _ _ next pc f decode effect atNext
  · simp only [c, if_true] at f decode
    simp only [instructionWidth, c, if_true] at effect
    exact retire_compressed executeLeaf _ _ _ next pc f decode effect atNext

theorem site_injective {base : Address} {i j : Nat} (hi : i ∈ rvSites) (hj : j ∈ rvSites)
    (pc : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have a := congrArg (· - base) pc
  have iBound := site_bound hi
  have jBound := site_bound hj
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at a
  have b := congrArg BitVec.toNat a
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] using b


abbrev r : BitVec 5 → regidx := .Regidx
abbrev cr : BitVec 3 → cregidx := .Cregidx

def instructionAt : Nat → instruction
  | 0 => .C_ADDI16SP (-3)
  | 2 => .C_SDSP (5, r 1)
  | 4 => .LOAD (0, r 11, r 5, false, 8)
  | 8 => .C_ADD (r 5, r 10)
  | 10 => .C_SDSP (0, r 10)
  | 12 => .C_SDSP (1, r 5)
  | 14 => .C_LDSP (1, r 5)
  | 16 => .LOAD (200, r 5, r 6, true, 1)
  | 20 => .BTYPE (48, r 0, r 6, .BEQ)
  | 24 => .LOAD (208, r 5, r 7, false, 8)
  | 28 => .LOAD (216, r 5, r 12, false, 8)
  | 32 => .LOAD (112, r 5, r 13, false, 8)
  | 36 => .BTYPE (32, r 7, r 13, .BLTU)
  | 40 => .BTYPE (6, r 12, r 13, .BGEU)
  | 44 => .C_MV (r 13, r 12)
  | 46 => .STORE (112, r 13, r 5, 8)
  | 50 => .ITYPE (200, r 5, r 10, .ADDI)
  | 54 => .C_LI (6, r 11)
  | 56 => .C_SDSP (2, r 0)
  | 58 => .C_SDSP (3, r 11)
  | 60 => .C_ADDI4SPN (cr 3, 4)
  | 62 => .JAL (578, r 1)
  | 66 => .C_J (-26)
  | 68 => .C_LDSP (1, r 5)
  | 70 => .LOAD (72, r 5, r 6, false, 8)
  | 74 => .BTYPE (58, r 0, r 6, .BEQ)
  | 78 => .C_LDSP (0, r 10)
  | 80 => .RTYPE (r 6, r 10, r 7, .ADD)
  | 84 => .LOAD (8, r 7, r 12, false, 8)
  | 88 => .LOAD (88, r 5, r 13, false, 8)
  | 92 => .C_ADD (r 12, r 13)
  | 94 => .LOAD (112, r 5, r 13, false, 8)
  | 98 => .BTYPE (34, r 12, r 13, .BLTU)
  | 102 => .STORE (88, r 12, r 5, 8)
  | 106 => .LOAD (0, r 7, r 7, false, 8)
  | 110 => .STORE (72, r 7, r 5, 8)
  | 114 => .BTYPE (8, r 0, r 7, .BNE)
  | 118 => .STORE (80, r 0, r 5, 8)
  | 122 => .C_SDSP (2, r 6)
  | 124 => .C_ADDI4SPN (cr 3, 4)
  | 126 => .JAL (-40686, r 1)
  | 130 => .C_J (-31)
  | 132 => .LOAD (200, r 5, r 6, false, 8)
  | 136 => .BTYPE (28, r 0, r 6, .BGE)
  | 140 => .LOAD (112, r 5, r 6, false, 8)
  | 144 => .LOAD (96, r 5, r 7, false, 8)
  | 148 => .BTYPE (16, r 7, r 6, .BLTU)
  | 152 => .LOAD (48, r 5, r 6, false, 8)
  | 156 => .ITYPE (64, r 6, r 6, .ORI)
  | 160 => .STORE (48, r 6, r 5, 8)
  | 164 => .C_LI (0, r 10)
  | 166 => .C_LDSP (5, r 1)
  | 168 => .C_ADDI16SP 3
  | 170 => .C_JR (r 1)
  | _ => .C_JR (r 1)

private theorem decode_register (bits : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards bits).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb bits 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
theorem decode_image (s : RAMMachine) (off : Nat) (inImage : off ∈ rvSites)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
      else encdec_backwards (imageWord off)).run s = .ok (instructionAt off) s := by
  simp only [rvSites, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructionAt]
    first
    | (rw [if_pos (by decide)]; unfold encdec_compressed_backwards)
    | (rw [if_neg (by decide)]; unfold encdec_backwards)
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, compressed, landing,
        pause_enabled, encdec_bop_backwards, ↓reduceIte, Bool.true_or]
    rfl


end Quic.StreamAdvance.RISCV64
