import Proofs.QuicStreamAckedRISCV64Runs
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


theorem patch_byte (s : RAMMachine) (addr : Address) (v : BitVec 8) :
    patch s addr 1 v = patchRAM s addr v := by
  simp [patch,show List.range 1 = [0] by rfl]

open Sail.ConcurrencyInterfaceV1.PreSail

theorem store1 (entry : Loaded l a) (frame : CallFrame a s)
    (imm : BitVec 12) (base src : regidx) (pointer value : Address)
    (ptr : (rX_bits base).run s = .ok pointer s) (readSrc : (rX_bits src).run s = .ok value s)
    (scope : canWrite (buffers a) (pointer+sign_extend (m := 64) imm) 1) :
    (execute_STORE imm src base 1).run s =
      .ok (.Retire_Success ()) (patch s (a.physical (pointer+sign_extend (m := 64) imm)) 1
        (value.setWidth 8)) := by
  have g := entry.stores s frame _ 1 scope
  obtain ⟨status, mode, atStatus, mp, translation⟩ := entry.translation s frame
  have grant : OrdinaryByteWrite s (pointer+sign_extend (m := 64) imm)
      (a.physical (pointer+sign_extend (m := 64) imm)) :=
    ⟨g.trans, g.permit, fun v => by rw [← patch_byte]; exact g.data v,
      g.unmasked, g.page, ⟨_,atStatus,mp⟩, (entry.live s frame).1, ⟨_,translation⟩⟩
  have access := registerByteWrite base ptr grant (value.setWidth 8)
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8*1) =
      value.setWidth 8 := by
    change (value.extractLsb' 0 8).setWidth 8 = value.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [patch_byte]
  simp only [execute_STORE, run_bind, run_pure, width, readSrc]
  erw [low, access]
  rfl

theorem one_store1 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off base src : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (baseKnown : ReadableReg base) (srcKnown : ReadableReg src)
    (ptr value dest : Address) (hasBase : HasWord s base ptr) (hasSrc : HasWord s src value)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .STORE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 base), 1))
    (addr : ptr+sign_extend (m := 64) imm = dest)
    (scope : canWrite (buffers a) dest 1) :
    let t := storeStep load.actualEntry off s (a.physical dest) 1 (value.setWidth 8)
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_store entry h site dest 1 _ scope
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  have ex := store1 entry f imm _ _ ptr value
    (stage_reads _ _ _ _ baseKnown hasBase) (stage_reads _ _ _ _ srcKnown hasSrc)
    (addr.symm ▸ scope)
  rw [addr] at ex
  exact ex


def callStep (base dest : Address) (off : Nat) (s : RAMMachine) : RAMMachine :=
  put (put (put (stage base off s) .nextPC dest) .x1 (address base (off+4))) .PC dest

theorem one_call (entry : Loaded l a) {off : Nat} (h : At (a := a) l s off)
    (site : off ∈ rvSites) (imm : BitVec 21)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .JAL (imm, r 1))
    (width : instructionWidth off = 4) (dest : Address)
    (target : address l.actualEntry off + sign_extend (m := 64) imm = dest)
    (aligned : Sail.BitVec.access dest 0 = 0#1) :
    let t := callStep l.actualEntry dest off s
    Steps l.actualEntry [observe (address l.actualEntry off) off s] s t ∧
      t.regs.get? .PC = some dest ∧ CallFrame a t := by
  let st := stage l.actualEntry off s
  have f := h.frame.trans (stage_frame a l.actualEntry off s)
  have pc : st.regs.get? .PC = some (address l.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have next : st.regs.get? .nextPC = some (address l.actualEntry (off+4)) := by
    simp only [st,stage,read_put,width,address,BitVec.ofNat_add,BitVec.add_assoc]
  have effect := callEffect st _ _ imm pc next (target.symm ▸ aligned) (entry.live _ f).2.1
  rw [target] at effect
  have ran := retire_linked_at entry h site dest
    (by unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf; rw [encoding]; exact effect)
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  have g := f.trans (resident_put _ _ .nextPC dest (by simp [ScratchRegister]))
  exact ⟨.wrapper site h.pc ran (.stop _),read_put _ _ _,
    (g.regWrite 1 (Or.inl rfl) (address l.actualEntry (off+4))).pc _⟩

end Quic.StreamAcked.RISCV64
