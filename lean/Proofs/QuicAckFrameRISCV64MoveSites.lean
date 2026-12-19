import Proofs.QuicAckFrameRISCV64Ops

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}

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
    {s : RAMMachine} {off target lhs rhs : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (imm : BitVec 13) (x y : Address)
    (lknown : ReadableReg lhs) (rknown : ReadableReg rhs) (lword : HasWord s lhs x) (rword : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .BTYPE (imm, r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs), .BLTU))
    (dest : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry target)
    (even : target % 2 = 0) :
    let t := if decide (x.toNat < y.toNat) then jumpStep load.actualEntry off s (address load.actualEntry target)
      else skipStep load.actualEntry off s
    let next := if decide (x.toNat < y.toNat) then target else off + instructionWidth off
    Runs a [observe (address load.actualEntry off) off s] s t ∧ At (a := a) load t next := by
  let st := stage load.actualEntry off s
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  have compressed := (entry.controls st f).2.1
  have pc : st.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have effect := bltu_effect st _ _ _ _ imm _ _ pc
    (stage_reads _ _ lhs _ lknown lword) (stage_reads _ _ rhs _ rknown rword)
    dest (address_aligned entry target even) compressed
  by_cases taken : decide (x.toNat < y.toNat)
  · simp only [taken, if_true] at effect ⊢
    obtain ⟨ran, pc, fr⟩ := one_jump entry h site _ (by unfold executeLeaf; rw [encoding]; exact effect)
    exact ⟨ran, ⟨pc, fr⟩⟩
  · simp only [taken, if_false] at effect ⊢
    exact one_skip entry h site (by unfold executeLeaf; rw [encoding]; exact effect)

theorem HasWord.skip {k off : Nat} {base v : Address}  (h : HasWord s k v) :
    HasWord (skipStep base off s) k v :=
  skip_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem HasWord.jump {k off : Nat} {base v : Address} {dest : Address} (h : HasWord s k v) :
    HasWord (jumpStep base off s dest) k v :=
  jump_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)


theorem atMove18 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 18)) (putBegin k + 18) s =
      ⟨address b (putBegin k + 18),fetchWidth (address b (putBegin k + 18)) (putBegin k + 18),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite18 (k : Fin 6) :
    (putBegin k + 18) ∈ rvSites ∧ instructionWidth (putBegin k + 18) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc18 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 18))) = .BTYPE (4,r 0,r 10,.BEQ) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveTo18 (k : Fin 6) (b : Address) :
    address b (putBegin k + 18) + sign_extend (m := 64) (4 : BitVec 13) =
      address b (putBegin k + 22) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven18 (k : Fin 6) : (putBegin k + 22) % 2 = 0 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem atMove22 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 22)) (putBegin k + 22) s =
      ⟨address b (putBegin k + 22),fetchWidth (address b (putBegin k + 22)) (putBegin k + 22),[(.read,reg s .x2 + 144,8)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite22 (k : Fin 6) :
    (putBegin k + 22) ∈ rvSites ∧ instructionWidth (putBegin k + 22) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc22 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 22))) = .LOAD (144,r 2,r 10,false,8) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove24 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 24)) (putBegin k + 24) s =
      ⟨address b (putBegin k + 24),fetchWidth (address b (putBegin k + 24)) (putBegin k + 24),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite24 (k : Fin 6) :
    (putBegin k + 24) ∈ rvSites ∧ instructionWidth (putBegin k + 24) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc24 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 24))) = .ITYPE (136,r 2,r 11,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove26 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 26)) (putBegin k + 26) s =
      ⟨address b (putBegin k + 26),fetchWidth (address b (putBegin k + 26)) (putBegin k + 26),[(.read,reg s .x2 + 128,8)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite26 (k : Fin 6) :
    (putBegin k + 26) ∈ rvSites ∧ instructionWidth (putBegin k + 26) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc26 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 26))) = .LOAD (128,r 2,r 12,false,8) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove28 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 28)) (putBegin k + 28) s =
      ⟨address b (putBegin k + 28),fetchWidth (address b (putBegin k + 28)) (putBegin k + 28),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite28 (k : Fin 6) :
    (putBegin k + 28) ∈ rvSites ∧ instructionWidth (putBegin k + 28) = 4 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc28 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 28))) = .RTYPE (r 11,r 10,r 13,.OR) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove32 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 32)) (putBegin k + 32) s =
      ⟨address b (putBegin k + 32),fetchWidth (address b (putBegin k + 32)) (putBegin k + 32),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite32 (k : Fin 6) :
    (putBegin k + 32) ∈ rvSites ∧ instructionWidth (putBegin k + 32) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc32 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 32))) = .ITYPE (7,r 13,r 13,.ANDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove34 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 34)) (putBegin k + 34) s =
      ⟨address b (putBegin k + 34),fetchWidth (address b (putBegin k + 34)) (putBegin k + 34),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite34 (k : Fin 6) :
    (putBegin k + 34) ∈ rvSites ∧ instructionWidth (putBegin k + 34) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc34 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 34))) = .BTYPE (20,r 0,r 13,.BNE) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveTo34 (k : Fin 6) (b : Address) :
    address b (putBegin k + 34) + sign_extend (m := 64) (20 : BitVec 13) =
      address b (putBegin k + 54) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven34 (k : Fin 6) : (putBegin k + 54) % 2 = 0 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem atMove36 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 36)) (putBegin k + 36) s =
      ⟨address b (putBegin k + 36),fetchWidth (address b (putBegin k + 36)) (putBegin k + 36),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite36 (k : Fin 6) :
    (putBegin k + 36) ∈ rvSites ∧ instructionWidth (putBegin k + 36) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc36 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 36))) = .ITYPE (8,r 0,r 14,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove38 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 38)) (putBegin k + 38) s =
      ⟨address b (putBegin k + 38),fetchWidth (address b (putBegin k + 38)) (putBegin k + 38),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite38 (k : Fin 6) :
    (putBegin k + 38) ∈ rvSites ∧ instructionWidth (putBegin k + 38) = 4 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc38 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 38))) = .BTYPE (16,r 14,r 12,.BLTU) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveTo38 (k : Fin 6) (b : Address) :
    address b (putBegin k + 38) + sign_extend (m := 64) (16 : BitVec 13) =
      address b (putBegin k + 54) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven38 (k : Fin 6) : (putBegin k + 54) % 2 = 0 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem atMove42 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 42)) (putBegin k + 42) s =
      ⟨address b (putBegin k + 42),fetchWidth (address b (putBegin k + 42)) (putBegin k + 42),[(.read,reg s .x11,8)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite42 (k : Fin 6) :
    (putBegin k + 42) ∈ rvSites ∧ instructionWidth (putBegin k + 42) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc42 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 42))) = .LOAD (0,r 11,r 15,false,8) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove44 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 44)) (putBegin k + 44) s =
      ⟨address b (putBegin k + 44),fetchWidth (address b (putBegin k + 44)) (putBegin k + 44),[(.write,reg s .x10,8)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite44 (k : Fin 6) :
    (putBegin k + 44) ∈ rvSites ∧ instructionWidth (putBegin k + 44) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc44 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 44))) = .STORE (0,r 15,r 10,8) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove46 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 46)) (putBegin k + 46) s =
      ⟨address b (putBegin k + 46),fetchWidth (address b (putBegin k + 46)) (putBegin k + 46),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite46 (k : Fin 6) :
    (putBegin k + 46) ∈ rvSites ∧ instructionWidth (putBegin k + 46) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc46 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 46))) = .ITYPE (8,r 10,r 10,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove48 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 48)) (putBegin k + 48) s =
      ⟨address b (putBegin k + 48),fetchWidth (address b (putBegin k + 48)) (putBegin k + 48),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite48 (k : Fin 6) :
    (putBegin k + 48) ∈ rvSites ∧ instructionWidth (putBegin k + 48) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc48 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 48))) = .ITYPE (8,r 11,r 11,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove50 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 50)) (putBegin k + 50) s =
      ⟨address b (putBegin k + 50),fetchWidth (address b (putBegin k + 50)) (putBegin k + 50),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite50 (k : Fin 6) :
    (putBegin k + 50) ∈ rvSites ∧ instructionWidth (putBegin k + 50) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc50 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 50))) = .ITYPE (-8,r 12,r 12,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove52 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 52)) (putBegin k + 52) s =
      ⟨address b (putBegin k + 52),fetchWidth (address b (putBegin k + 52)) (putBegin k + 52),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite52 (k : Fin 6) :
    (putBegin k + 52) ∈ rvSites ∧ instructionWidth (putBegin k + 52) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc52 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 52))) = .JAL (-14,r 0) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveTo52 (k : Fin 6) (b : Address) :
    address b (putBegin k + 52) + sign_extend (m := 64) (-14 : BitVec 21) =
      address b (putBegin k + 38) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven52 (k : Fin 6) : (putBegin k + 38) % 2 = 0 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem atMove54 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 54)) (putBegin k + 54) s =
      ⟨address b (putBegin k + 54),fetchWidth (address b (putBegin k + 54)) (putBegin k + 54),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite54 (k : Fin 6) :
    (putBegin k + 54) ∈ rvSites ∧ instructionWidth (putBegin k + 54) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc54 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 54))) = .BTYPE (18,r 0,r 12,.BEQ) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveTo54 (k : Fin 6) (b : Address) :
    address b (putBegin k + 54) + sign_extend (m := 64) (18 : BitVec 13) =
      address b (putBegin k + 72) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven54 (k : Fin 6) : (putBegin k + 72) % 2 = 0 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem atMove56 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 56)) (putBegin k + 56) s =
      ⟨address b (putBegin k + 56),fetchWidth (address b (putBegin k + 56)) (putBegin k + 56),[(.read,reg s .x11,1)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite56 (k : Fin 6) :
    (putBegin k + 56) ∈ rvSites ∧ instructionWidth (putBegin k + 56) = 4 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc56 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 56))) = .LOAD (0,r 11,r 15,true,1) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove60 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 60)) (putBegin k + 60) s =
      ⟨address b (putBegin k + 60),fetchWidth (address b (putBegin k + 60)) (putBegin k + 60),[(.write,reg s .x10,1)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite60 (k : Fin 6) :
    (putBegin k + 60) ∈ rvSites ∧ instructionWidth (putBegin k + 60) = 4 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc60 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 60))) = .STORE (0,r 15,r 10,1) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove64 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 64)) (putBegin k + 64) s =
      ⟨address b (putBegin k + 64),fetchWidth (address b (putBegin k + 64)) (putBegin k + 64),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite64 (k : Fin 6) :
    (putBegin k + 64) ∈ rvSites ∧ instructionWidth (putBegin k + 64) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc64 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 64))) = .ITYPE (1,r 10,r 10,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove66 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 66)) (putBegin k + 66) s =
      ⟨address b (putBegin k + 66),fetchWidth (address b (putBegin k + 66)) (putBegin k + 66),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite66 (k : Fin 6) :
    (putBegin k + 66) ∈ rvSites ∧ instructionWidth (putBegin k + 66) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc66 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 66))) = .ITYPE (1,r 11,r 11,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove68 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 68)) (putBegin k + 68) s =
      ⟨address b (putBegin k + 68),fetchWidth (address b (putBegin k + 68)) (putBegin k + 68),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite68 (k : Fin 6) :
    (putBegin k + 68) ∈ rvSites ∧ instructionWidth (putBegin k + 68) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc68 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 68))) = .ITYPE (-1,r 12,r 12,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove70 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 70)) (putBegin k + 70) s =
      ⟨address b (putBegin k + 70),fetchWidth (address b (putBegin k + 70)) (putBegin k + 70),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite70 (k : Fin 6) :
    (putBegin k + 70) ∈ rvSites ∧ instructionWidth (putBegin k + 70) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc70 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 70))) = .JAL (-16,r 0) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveTo70 (k : Fin 6) (b : Address) :
    address b (putBegin k + 70) + sign_extend (m := 64) (-16 : BitVec 21) =
      address b (putBegin k + 54) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven70 (k : Fin 6) : (putBegin k + 54) % 2 = 0 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Quic.AckFrame.RISCV64
