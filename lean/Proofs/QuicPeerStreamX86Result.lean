import Proofs.QuicPeerStreamX86AfterLookup
import Proofs.QuicPeerStreamHit

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem publish_pc (e : Loaded load a) : canonical (a.b.entry + 217) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,
    by simp [Buffers.images],e.geometry.site (d := 217) (by change 217 < (fetchImage os.profile).length; cases os <;> decide)⟩).2

theorem compare_ne (a b : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  have qMask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,qMask]
  bv_omega

def resultLog (p : Buffers) : List Event :=
  [⟨p.entry + 63, 5, [(.read,frameBase p + 8,8)]⟩,
   ⟨p.entry + 68, 4, []⟩,
   ⟨p.entry + 72, 6, []⟩]

theorem result (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 63)
    (status : s.regs.rax = 0) (id : s.regs.rbp = BitVec.ofNat 64 a.input.id.val)
    {value : Address} (read : wordAt (bytes s.mem) (a.b.lookupOut os.profile) = value) :
    ∃ t, Runs a (resultLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if value ≠ -1 then 217 else 78) ∧
      t.regs.rax = 0 ∧ t.regs.rbp = BitVec.ofNat 64 a.input.id.val ∧ t.regs.rcx = value := by
  have cell := outputCell e
  have p20 := c.atPC (off := 63) pc
  let u21 := op488b4c2408 s
  have r20 := site20 e p20
  have p21 : At a u21 68 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  let u22 := op4883f9ff u21
  have r21 := site21 e p21
  have p22 : At a u22 72 := by
    refine ⟨?_,c.live,c.frame⟩
    change u21.rip + 4 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  have r22 := site22 e p22
  have val : u22.regs.rcx = value := by
    change s.mem.readSize .q (s.regs.rsp+8) = _
    rw [c.sp,result_address a,read_word _ _ cell.fit,read]
  have bit : Cc.ne.eval u22.flags = decide (value ≠ -1) := by
    change Cc.ne.eval (Flags.sub .q u21.regs.rcx (-1) u21.flags) = _
    rw [compare_ne]; rw [← val]; rfl
  have path := ((r20.append r21).append r22)
  let dest := if value ≠ -1 then 217 else 78
  let t := {u22 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,rfl,status,id,val⟩
  have eq : op0f858b000000 u22 = t := by
    unfold op0f858b000000 t dest
    rw [bit,p22.pc]
    simp only [decide_eq_true_eq]
    by_cases h : value ≠ -1
    · have dst : (buffers a).entry + BitVec.ofNat 64 72 + 6 + 139 =
          a.b.entry + 217 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,publish_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p20.pc,p21.pc,p22.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,c.sp] at path
  exact path

end Quic.PeerStream.X86_64
