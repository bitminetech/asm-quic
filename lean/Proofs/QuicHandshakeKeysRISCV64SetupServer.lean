import Proofs.QuicHandshakeKeysRISCV64ExtractCall
import Proofs.QuicHandshakeKeysRISCV64ExpandCall
import Proofs.QuicHandshakeKeysRISCV64Jump
noncomputable section
namespace Quic.HandshakeKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}



def serverLog (base : Address) := [quiet base 70,quiet base 74,quiet base 78,quiet base 82,quiet base 84,quiet base 88]

theorem serverPath (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 70) :
    ∃ u, Path base t (serverLog base) u ∧ u.mem = t.mem ∧ ReadySecret p base s u .server 92 := by
  let t1 := set t (offset base 74) 10 (tls s+88)
  have src0 : HasWord t 18 (tls s) := by
    exact h.block
  obtain ⟨p1,a1⟩ := pos.addi e src0 (.inr (valid 18 (by decide))) 10 (valid 10 (by decide)) 88 site70
  have val0 : (tls s : Address) + sign_extend (m:=64) (88 : BitVec 12) = (tls s+88 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val0] at p1 a1
  let t2 := set t1 (offset base 78) 11 (offset base 74 + 12288)
  obtain ⟨p2,a2⟩ := a1.upper e site74
  let t3 := set t2 (offset base 82) 11 (literal (pointers base s) .server)
  have src2 : HasWord t2 11 (offset base 74 + 12288) := by
    exact wrote _ _ _ _ (by decide)
  obtain ⟨p3,a3⟩ := a2.addi e src2 (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) 2018 site78
  have val2 : (offset base 74 + 12288 : Address) + sign_extend (m:=64) (2018 : BitVec 12) = (literal (pointers base s) .server : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val2] at p3 a3
  let t4 := set t3 (offset base 84) 12 (12)
  obtain ⟨p4,a4⟩ := a3.addi e (zero t3) (.inl rfl) 12 (valid 12 (by decide)) 12 site82
  have val3 : (0 : Address) + sign_extend (m:=64) (12 : BitVec 12) = (12 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val3] at p4 a4
  let t5 := set t4 (offset base 88) 13 (buffer (pointers base s) .server)
  have src4 : HasWord t4 18 (tls s) := by
    iterate 4 refine HasWord.keep ?_ (by decide)
    exact h.block
  obtain ⟨p5,a5⟩ := a4.addi e src4 (.inr (valid 18 (by decide))) 13 (valid 13 (by decide)) 152 site84
  have val4 : (tls s : Address) + sign_extend (m:=64) (152 : BitVec 12) = (buffer (pointers base s) .server : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val4] at p5 a5
  have call := a5.invoke (alignedCalls e).1 e site88
    (by simp only [secretPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let u := invoked base (secretPC base) 92 t5
  have frame : Frame s u (writes p s) :=
    frame_put (frame_put (frame_put (stageFrame a5 _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl
  have resident : Resident p base s u := by
    refine h.move rfl ?_ ?_ ?_ ?_ frame
    · refine invokedWord ?_ (by decide)
      iterate 5 refine HasWord.keep ?_ (by decide)
      exact h.sp
    · refine invokedWord ?_ (by decide)
      iterate 5 refine HasWord.keep ?_ (by decide)
      exact h.owner
    · refine invokedWord ?_ (by decide)
      iterate 5 refine HasWord.keep ?_ (by decide)
      exact h.block
    · unfold u invoked t5 t4 t3 t2 t1 set stage
      repeat apply Native.initialized_put
      exact h.init
  refine ⟨u,p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (call))))),rfl,⟨resident,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),by decide,by decide⟩,
    read_put _ _ _,?_⟩
  have reg10 : u.regs.get? .x10 = some (tls s+88) := by
    change HasWord u 10 (tls s+88)
    refine invokedWord ?_ (by decide)
    iterate 4 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  have reg11 : u.regs.get? .x11 = some (literal (pointers base s) .server) := by
    change HasWord u 11 (literal (pointers base s) .server)
    refine invokedWord ?_ (by decide)
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  have reg12 : u.regs.get? .x12 = some (12) := by
    change HasWord u 12 (12)
    refine invokedWord ?_ (by decide)
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  have reg13 : u.regs.get? .x13 = some (buffer (pointers base s) .server) := by
    change HasWord u 13 (buffer (pointers base s) .server)
    refine invokedWord ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  have block : Quic.DeriveSecret.RISCV64.tls u = tls s := resident.tlsEq
  simp only [Quic.DeriveSecret.RISCV64.pointers,block,reg10,reg11,reg12,reg13,Option.getD_some]
  rfl

end Quic.HandshakeKeys.RISCV64
