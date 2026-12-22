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



def beginLog (base : Address) := [quiet base 28,quiet base 32,quiet base 36,quiet base 40,quiet base 44]

theorem beginPath (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 28) :
    ∃ u, Path base t (beginLog base) u ∧ u.mem = t.mem ∧ ReadyExtract p base s u false 48 := by
  let t1 := set t (offset base 32) 10 (offset base 28 + 12288)
  obtain ⟨p1,a1⟩ := pos.upper10 e site28
  let t2 := set t1 (offset base 36) 10 (base+14240)
  have src1 : HasWord t1 10 (offset base 28 + 12288) := by
    exact wrote _ _ _ _ (by decide)
  obtain ⟨p2,a2⟩ := a1.addi e src1 (.inr (valid 10 (by decide))) 10 (valid 10 (by decide)) 1924 site32
  have val1 : (offset base 28 + 12288 : Address) + sign_extend (m:=64) (1924 : BitVec 12) = (base+14240 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val1] at p2 a2
  let t3 := set t2 (offset base 40) 11 (tls s+56)
  have src2 : HasWord t2 18 (tls s) := by
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact h.block
  obtain ⟨p3,a3⟩ := a2.addi e src2 (.inr (valid 18 (by decide))) 11 (valid 11 (by decide)) 56 site36
  have val2 : (tls s : Address) + sign_extend (m:=64) (56 : BitVec 12) = (tls s+56 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val2] at p3 a3
  let t4 := set t3 (offset base 44) 12 (tls s+88)
  have src3 : HasWord t3 18 (tls s) := by
    iterate 3 refine HasWord.keep ?_ (by decide)
    exact h.block
  obtain ⟨p4,a4⟩ := a3.addi e src3 (.inr (valid 18 (by decide))) 12 (valid 12 (by decide)) 88 site40
  have val3 : (tls s : Address) + sign_extend (m:=64) (88 : BitVec 12) = (tls s+88 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val3] at p4 a4
  have call := a4.invoke (alignedCalls e).2.2.1 e site44
    (by simp only [extractPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let u := invoked base (extractPC base) 48 t4
  have frame : Frame s u (writes p s) :=
    frame_put (frame_put (frame_put (stageFrame a4 _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl
  have resident : Resident p base s u := by
    refine h.move rfl ?_ ?_ ?_ ?_ frame
    · refine invokedWord ?_ (by decide)
      iterate 4 refine HasWord.keep ?_ (by decide)
      exact h.sp
    · refine invokedWord ?_ (by decide)
      iterate 4 refine HasWord.keep ?_ (by decide)
      exact h.owner
    · refine invokedWord ?_ (by decide)
      iterate 4 refine HasWord.keep ?_ (by decide)
      exact h.block
    · unfold u invoked t4 t3 t2 t1 set stage
      repeat apply Native.initialized_put
      exact h.init
  refine ⟨u,p1.trans (p2.trans (p3.trans (p4.trans (call)))),rfl,⟨resident,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),by decide,by decide⟩,
    read_put _ _ _,?_⟩
  have reg10 : u.regs.get? .x10 = some (base+14240) := by
    change HasWord u 10 (base+14240)
    refine invokedWord ?_ (by decide)
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  have reg11 : u.regs.get? .x11 = some (tls s+56) := by
    change HasWord u 11 (tls s+56)
    refine invokedWord ?_ (by decide)
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  have reg12 : u.regs.get? .x12 = some (tls s+88) := by
    change HasWord u 12 (tls s+88)
    refine invokedWord ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  simp only [Quic.HkdfExtract.RISCV64.pointers,reg10,reg11,reg12,Option.getD_some]
  rfl

end Quic.HandshakeKeys.RISCV64
