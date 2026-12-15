import Proofs.QuicRangesAddRISCV64Scan

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

attribute [local irreducible] bytes listBytes

def wordStoreState (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (off width offset : Nat) (value : Address) : RAMMachine :=
  put (patchWord (stage load s off width) (c.listPhysical + BitVec.ofNat 64 offset) value)
    .PC (atOffset load.actualEntry (off+width))

def countStoreState (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (off width : Nat)
    (value : BitVec 8) : RAMMachine :=
  put (patchRAM (stage load s off width) c.listPhysical value) .PC (atOffset load.actualEntry (off+width))

private theorem patch_word_regs (s : RAMMachine) (physical value : Address) :
    (patchWord s physical value).regs = s.regs := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide]

theorem word_store_pc (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (off width offset : Nat) (value : Address) :
    (wordStoreState load c s off width offset value).regs.get? .PC =
      some (atOffset load.actualEntry (off+width)) := read_put _ _ _

theorem count_store_pc (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (off width : Nat) (value : BitVec 8) :
    (countStoreState load c s off width value).regs.get? .PC =
      some (atOffset load.actualEntry (off+width)) := read_put _ _ _

theorem word_store_reg (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (off width offset : Nat)
    (value : Address) (r : ScratchGPR) :
    ScratchGPR.get (wordStoreState load c s off width offset value) r = ScratchGPR.get s r := by
  rw [wordStoreState, ScratchGPR.get_pc]
  have regs : (patchWord (stage load s off width) (c.listPhysical + BitVec.ofNat 64 offset) value).regs =
      (stage load s off width).regs := patch_word_regs _ _ _
  cases r <;> simp only [ScratchGPR.get, regs] <;> exact read_put_other _ _ _ _ (by decide)

theorem count_store_reg (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (off width : Nat)
    (value : BitVec 8) (r : ScratchGPR) :
    ScratchGPR.get (countStoreState load c s off width value) r = ScratchGPR.get s r := by
  rw [countStoreState, ScratchGPR.get_pc]
  cases r <;> simp [ScratchGPR.get, patchRAM, stage, read_put_other]

theorem word_store_live {load : Load .linuxRV} {c : Invocation} {s : RAMMachine}
    (admitted : Admitted load c) (live : Tracked c s) (off width offset : Nat)
    (value : Address) (within : offset+8 ≤ listBytes (bytes c c.state) (layout load c)) :
    Tracked c (wordStoreState load c s off width offset value) :=
  stable_put c (stable_word admitted (stage_live live off width) offset value within) _ _ (by simp [ScratchRegister])

theorem count_store_live {load : Load .linuxRV} {c : Invocation} {s : RAMMachine}
    (admitted : Admitted load c) (live : Tracked c s) (off width : Nat) (value : BitVec 8) :
    Tracked c (countStoreState load c s off width value) :=
  stable_put c (stable_count admitted (stage_live live off width) value) _ _ (by simp [ScratchRegister])

def writeWord (memory : ByteMemory) (address : Nat) (word : Address) : ByteMemory :=
  fun q => if address ≤ q ∧ q < address+8 then
    (EthLib.Base.ByteOrder.toLE 8 word.toNat).getD (q-address) 0 else memory q

theorem word_store_bytes {load : Load .linuxRV} {c : Invocation} {s : RAMMachine}
    (input : Entered registered load c) (off width offset : Nat) (value : Address)
    (within : offset+8 ≤ listBytes (bytes c c.state) (layout load c)) :
    bytes c (wordStoreState load c s off width offset value) =
      writeWord (bytes c s) (c.list.toNat+offset) value := by
  rw [wordStoreState, put_bytes, projected_word_store input.1 input.2 _ _ within, stage, put_bytes]
  rfl

theorem count_store_bytes {load : Load .linuxRV} {c : Invocation} {s : RAMMachine}
    (input : Entered registered load c) (off width : Nat) (value : BitVec 8) :
    bytes c (countStoreState load c s off width value) =
      fun q => if q = c.list.toNat then UInt8.ofBitVec value else bytes c s q := by
  rw [countStoreState, put_bytes, projected_count_store input.1 input.2, stage, put_bytes]

theorem store_word {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (input : Entered registered load c) (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (imm : BitVec 12) (src base : ScratchGPR) (pointer value : Address) (offset : Nat)
    (listed : expandedAt off = some (width, .STORE (imm, src.index, base.index, 8)))
    (ptr : ScratchGPR.get s base = some pointer) (data : ScratchGPR.get s src = some value)
    (address : pointer + imm.signExtend 64 = c.list + BitVec.ofNat 64 offset)
    (within : offset+8 ≤ listBytes (bytes c c.state) (layout load c)) (alignOffset : offset % 8 = 0) :
    transition load s (siteObs load off width [⟨.write, c.list + BitVec.ofNat 64 offset, 8⟩])
      (wordStoreState load c s off width offset value) := by
  obtain ⟨raw, decoded, expanded⟩ := decode_site input.1 live member pc listed
  let u := stage load s off width
  have uLive : Tracked c u := stage_live (load := load) live off width
  have grant := input.1.listWriteWords u offset uLive.1 within alignOffset
  rw [← address] at grant
  have baseAlign : c.list.toNat % 8 = 0 := input.2.listAlignment
  have aligned : (pointer + imm.signExtend 64).toNat % 8 = 0 := by
    rw [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), baseAlign, alignOffset]
  have ptrRead := stage_read load s off width base pointer ptr
  have valueRead := stage_read load s off width src value data
  have access := register_word_write base.index value ptrRead grant aligned
  have effect := execute_store_word u _ imm base.index src.index value valueRead access
  apply fetched_step member (site_apart input.2 off member) pc decoded
  · unfold observe
    rw [expanded, run_bind, base.read s pointer ptr]
    dsimp only
    rw [address]
    rfl
  · rw [site_next, execute, expanded]
    exact effect
  · rw [patch_word_regs]
    exact read_put _ _ _

theorem store_count {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (input : Entered registered load c) (live : Tracked c s) (member : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off)) (src base : ScratchGPR) (value : Address)
    (listed : expandedAt off = some (width, .STORE (0, src.index, base.index, 1)))
    (ptr : ScratchGPR.get s base = some c.list) (data : ScratchGPR.get s src = some value) :
    transition load s (siteObs load off width [⟨.write, c.list, 1⟩])
      (countStoreState load c s off width (value.setWidth 8)) := by
  obtain ⟨raw, decoded, expanded⟩ := decode_site input.1 live member pc listed
  let u := stage load s off width
  have uLive : Tracked c u := stage_live (load := load) live off width
  have grant := input.1.listWriteCount u uLive.1
  have address : c.list + sign_extend (m := 64) (0 : BitVec 12) = c.list := BitVec.add_zero _
  have ptrRead := stage_read load s off width base c.list ptr
  have valueRead := stage_read load s off width src value data
  have access := registerByteWrite (off := sign_extend (m := 64) (0 : BitVec 12)) base.index ptrRead
    (address.symm ▸ grant) (value.setWidth 8)
  have effect := execute_store_byte u _ 0 base.index src.index value valueRead access
  apply fetched_step member (site_apart input.2 off member) pc decoded
  · unfold observe
    rw [expanded, run_bind, base.read s c.list ptr]
    dsimp only
    rw [show c.list + BitVec.signExtend 64 (0 : BitVec 12) = c.list from address]
    rfl
  · rw [site_next, execute, expanded]
    exact effect
  · exact read_put _ _ _

end Quic.RangesAdd.RISCV64
