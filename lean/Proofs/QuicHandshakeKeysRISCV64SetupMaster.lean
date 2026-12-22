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



def masterLog (base : Address) := [quiet base 144,quiet base 148,quiet base 150,quiet base 154]

theorem masterPath (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 144) :
    ∃ u, Path base t (masterLog base) u ∧ u.mem = t.mem ∧ ReadyExtract p base s u true 158 := by
  let t1 := set t (offset base 148) 10 (tls s+184)
  have src0 : HasWord t 18 (tls s) := by
    exact h.block
  obtain ⟨p1,a1⟩ := pos.addi e src0 (.inr (valid 18 (by decide))) 10 (valid 10 (by decide)) 184 site144
  have val0 : (tls s : Address) + sign_extend (m:=64) (184 : BitVec 12) = (tls s+184 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val0] at p1 a1
  let t2 := set t1 (offset base 150) 11 (0)
  obtain ⟨p2,a2⟩ := a1.addi e (zero t1) (.inl rfl) 11 (valid 11 (by decide)) 0 site148
  have val1 : (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = (0 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val1] at p2 a2
  let t3 := set t2 (offset base 154) 12 (tls s+184)
  have src2 : HasWord t2 18 (tls s) := by
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact h.block
  obtain ⟨p3,a3⟩ := a2.addi e src2 (.inr (valid 18 (by decide))) 12 (valid 12 (by decide)) 184 site150
  have val2 : (tls s : Address) + sign_extend (m:=64) (184 : BitVec 12) = (tls s+184 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val2] at p3 a3
  have call := a3.invoke (alignedCalls e).2.2.1 e site154
    (by simp only [extractPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let u := invoked base (extractPC base) 158 t3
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
  have reg10 : u.regs.get? .x10 = some (tls s+184) := by
    change HasWord u 10 (tls s+184)
    refine invokedWord ?_ (by decide)
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  have reg11 : u.regs.get? .x11 = some (0) := by
    change HasWord u 11 (0)
    refine invokedWord ?_ (by decide)
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  have reg12 : u.regs.get? .x12 = some (tls s+184) := by
    change HasWord u 12 (tls s+184)
    refine invokedWord ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  simp only [Quic.HkdfExtract.RISCV64.pointers,reg10,reg11,reg12,Option.getD_some]
  rfl

end Quic.HandshakeKeys.RISCV64
