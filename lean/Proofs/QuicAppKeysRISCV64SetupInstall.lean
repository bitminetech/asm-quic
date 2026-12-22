import Proofs.QuicAppKeysRISCV64Jump
noncomputable section
namespace Quic.AppKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.AppKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


def installLog (base : Address) := [quiet base 72,quiet base 74,quiet base 78,quiet base 82]

theorem installPath (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 72) :
    ∃ u, Path base t (installLog base) u ∧ u.mem = t.mem ∧ ReadyInstall p base s u := by
  let t1 := set t (offset base 74) 10 (2)
  obtain ⟨p1,a1⟩ := pos.addi e (zero t) (.inl rfl) 10 (valid 10 (by decide)) 2 site72
  have val0 : (0 : Address) + sign_extend (m:=64) (2 : BitVec 12) = (2 : Address) := by
    rfl
  rw [val0] at p1 a1
  let t2 := set t1 (offset base 78) 11 (buffer (pointers base s) .client)
  have src1 : HasWord t1 9 (conn s) := by
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact h.owner
  obtain ⟨p2,a2⟩ := a1.addi e src1 (.inr (valid 9 (by decide))) 11 (valid 11 (by decide)) 1832 site74
  have val1 : (conn s : Address) + sign_extend (m:=64) (1832 : BitVec 12) = (buffer (pointers base s) .client : Address) := by
    simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val1] at p2 a2
  let t3 := set t2 (offset base 82) 12 (buffer (pointers base s) .server)
  have src2 : HasWord t2 9 (conn s) := by
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact h.owner
  obtain ⟨p3,a3⟩ := a2.addi e src2 (.inr (valid 9 (by decide))) 12 (valid 12 (by decide)) 1864 site78
  have val2 : (conn s : Address) + sign_extend (m:=64) (1864 : BitVec 12) = (buffer (pointers base s) .server : Address) := by
    simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val2] at p3 a3
  have call := a3.invoke (alignedCalls e).2.1 e site82
    (by simp only [installPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let u := invoked base (installPC base) 86 t3
  have frame : Frame s u (writes p s) :=
    frame_put (frame_put (frame_put (stageFrame a3 _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl
  have resident : Resident p base s u := by
    refine h.move rfl ?_ ?_ ?_ ?_ frame
    · refine invokedWord ?_ (by decide)
      iterate 3 refine HasWord.keep ?_ (by decide)
      exact h.sp
    · refine invokedWord ?_ (by decide)
      iterate 3 refine HasWord.keep ?_ (by decide)
      exact h.owner
    · refine invokedWord ?_ (by decide)
      iterate 3 refine HasWord.keep ?_ (by decide)
      exact h.block
    · unfold u invoked t3 t2 t1 set stage
      repeat apply Native.initialized_put
      exact h.init
  refine ⟨u,p1.trans (p2.trans (p3.trans (call))),rfl,⟨resident,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),by decide,by decide⟩,
    read_put _ _ _,?_⟩
  have reg10 : u.regs.get? .x10 = some (2) := by
    change HasWord u 10 (2)
    refine invokedWord ?_ (by decide)
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  have reg11 : u.regs.get? .x11 = some (buffer (pointers base s) .client) := by
    change HasWord u 11 (buffer (pointers base s) .client)
    refine invokedWord ?_ (by decide)
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  have reg12 : u.regs.get? .x12 = some (buffer (pointers base s) .server) := by
    change HasWord u 12 (buffer (pointers base s) .server)
    refine invokedWord ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  have owner : Quic.InstallKeys.RISCV64.conn u = conn s := resident.connEq
  simp only [Quic.InstallKeys.RISCV64.pointers,owner,Quic.InstallKeys.RISCV64.idx,
    Quic.InstallKeys.RISCV64.client,Quic.InstallKeys.RISCV64.server,reg10,reg11,reg12,Option.getD_some,poolPC]
  rfl

end Quic.AppKeys.RISCV64
