import Proofs.QuicPeerStreamX86Connect
import Proofs.QuicPeerStreamDirection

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

theorem reject_pc (e : Loaded load a) : canonical (a.b.entry + 112) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,
    by simp [Buffers.images],e.geometry.site (d := 112) (by change 112 < (fetchImage os.profile).length; cases os <;> decide)⟩).2

theorem test_direction (n : Nat) (u : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .b ((Value.trunc .b (BitVec.ofNat 64 n)) &&& 2#64) u f) =
      decide (2 ≤ n % 4) := by
  change (!((((BitVec.ofNat 64 n &&& 255#64) &&& 2#64) &&& 255#64) == 0#64)) = _
  rw [BitVec.and_assoc,BitVec.and_assoc]
  change (!(BitVec.ofNat 64 n &&& 2#64 == 0#64)) = _
  apply Bool.eq_iff_iff.mpr
  simp
  exact directionMask n

def gateLog (p : Buffers) : List Event :=
  [⟨p.entry + 34, 2, []⟩,
   ⟨p.entry + 36, 4, []⟩,
   ⟨p.entry + 40, 2, []⟩]

theorem gate (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 34)
    (state : s.regs.rdi = a.b.state) (req : s.regs.rsi = a.b.request)
    (id : s.regs.rbp = BitVec.ofNat 64 a.input.id.val) :
    ∃ t, Runs a (gateLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 (if 2 ≤ a.input.id.val % 4 then 112 else 42) ∧
      t.regs.rdi = a.b.state ∧ t.regs.rsi = a.b.request ∧
      t.regs.rbp = BitVec.ofNat 64 a.input.id.val ∧ t.regs.rcx = 0 := by
  have p13 := c.atPC (off := 34) pc
  let u14 := op31c9 s
  have r13 := site13 e p13
  have p14 : At a u14 36 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 2 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  let u15 := op40f6c502 u14
  have r14 := site14 e p14
  have p15 : At a u15 40 := by
    refine ⟨?_,c.live,c.frame⟩
    change u14.rip + 4 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  have r15 := site15 e p15
  have bit : Cc.ne.eval u15.flags = decide (2 ≤ a.input.id.val % 4) := by
    change Cc.ne.eval (Flags.logic .b ((Value.trunc .b s.regs.rbp) &&& 2#64) u14.undefBit.1 u14.flags) = _
    rw [id,test_direction]
  have path := ((r13.append r14).append r15)
  let dest := if 2 ≤ a.input.id.val % 4 then 112 else 42
  let t := {u15 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,rfl,state,req,id,rfl⟩
  have eq : op7546 u15 = t := by
    unfold op7546 t dest
    rw [bit,p15.pc]
    simp only [decide_eq_true_eq]
    by_cases h : 2 ≤ a.input.id.val % 4
    · have dst : (buffers a).entry + BitVec.ofNat 64 40 + 2 + 70 =
          a.b.entry + 112 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,reject_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p13.pc,p14.pc,p15.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,BitVec.add_zero] at path
  exact path

end Quic.PeerStream.X86_64
