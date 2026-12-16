import Proofs.QuicHandshakeCompleteRISCV64Evaluation
import Proofs.QuicHandshakeCompleteGeometry

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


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
    (by unfold executeLeaf execute; rw [encoding]; exact effect)
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  have g := f.trans (resident_put _ _ .nextPC dest (by simp [ScratchRegister]))
  exact ⟨.wrapper site h.pc ran (.stop _),read_put _ _ _,
    (g.regWrite 1 (Or.inl rfl) (address l.actualEntry (off+4))).pc _⟩

end Quic.HandshakeComplete.Machine.RISCV64
