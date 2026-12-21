import Proofs.QuicFrameAckX86Setup
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86DelaySites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

open Quic.V3.X86_64 (shifted readShifted)

theorem different (a b : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega

theorem amount {s : Cpu} {ex : Address} (rcx : s.regs.rcx = ex) (cap : ex.toNat ≤ 20) :
    Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) = ex.toNat := by
  simp only [Flags.shiftCount,Cpu.getReg,Regs.get,Value.trunc,Size.mask,
    Bool.false_eq_true,if_false,BitVec.toNat_setWidth,BitVec.toNat_and,rcx]
  change ((ex.toNat &&& (2^8 - 1)) % 2^8) % 64 = ex.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega : ex.toNat < 2^8),
    Nat.mod_eq_of_lt (by omega : ex.toNat < 2^8),Nat.mod_eq_of_lt (by omega : ex.toNat < 64)]

variable {s : Cpu} {q : Input}

theorem shlKeeps (act : Active a q s 189) (n : Nat) :
    let t := shifted s .shl .q .rax n 3
    Active a q t 192 ∧ t.mem = s.mem ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r8 = s.regs.r8 ∧
      t.regs.rcx = s.regs.rcx ∧ t.regs.rax = s.regs.rax <<< n := by
  intro t
  have mem : t.mem = s.mem := Quic.V3.X86_64.shiftedMemory _ _ _ _ _ _
  have live : t.ms = none := (Quic.V3.X86_64.shiftedRunning _ _ _ _ _ _).trans act.live
  have amb : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    by_cases zero : n = 0 <;> simp [t,shifted,zero,Quic.HeapFree.X86_64.ambient,
      Cpu.undefBit,Cpu.setFlags]
    unfold Flags.shiftFlags
    split <;> rfl
  have frame : Framed a t := by unfold Framed;rw [mem];exact act.frame
  have pc : t.rip = a.b.entry+192 := by
    change s.rip+3 = _
    rw [act.pc,BitVec.add_assoc];rfl
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have regs : t.regs = {s.regs with rax := s.regs.rax <<< n} := by
    unfold t
    rw [readShifted]
    simp [Value.writeView,Value.trunc,Size.mask,mask,Regs.get,Regs.set]
  refine ⟨⟨frame,pc,?_,?_,?_,?_,?_,live,(congrArg Prod.fst amb).trans act.direction,
    amb.trans act.ambient⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals rw [regs]
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  all_goals rfl

theorem shrKeeps (act : Active a q s 195) (n : Nat) :
    let t := shifted s .shr .q .r9 n 3
    Active a q t 198 ∧ t.mem = s.mem ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r8 = s.regs.r8 ∧
      t.regs.rax = s.regs.rax ∧ t.regs.r9 = s.regs.r9 >>> n := by
  intro t
  have mem : t.mem = s.mem := Quic.V3.X86_64.shiftedMemory _ _ _ _ _ _
  have live : t.ms = none := (Quic.V3.X86_64.shiftedRunning _ _ _ _ _ _).trans act.live
  have amb : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    by_cases zero : n = 0 <;> simp [t,shifted,zero,Quic.HeapFree.X86_64.ambient,
      Cpu.undefBit,Cpu.setFlags]
    unfold Flags.shiftFlags
    split <;> rfl
  have frame : Framed a t := by unfold Framed;rw [mem];exact act.frame
  have pc : t.rip = a.b.entry+198 := by
    change s.rip+3 = _
    rw [act.pc,BitVec.add_assoc];rfl
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have regs : t.regs = {s.regs with r9 := s.regs.r9 >>> n} := by
    unfold t
    rw [readShifted]
    simp [Value.writeView,Value.trunc,Size.mask,mask,Regs.get,Regs.set]
  refine ⟨⟨frame,pc,?_,?_,?_,?_,?_,live,(congrArg Prod.fst amb).trans act.direction,
    amb.trans act.ambient⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals rw [regs]
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  all_goals rfl

end Quic.FrameAck.X86_64
