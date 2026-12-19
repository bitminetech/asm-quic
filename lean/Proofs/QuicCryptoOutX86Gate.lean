import Proofs.QuicCryptoOutX86Compare
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem save_low (e : Loaded load a) (j : Nat) (hj : j < (saved a).length) :
    (frameBase a.b).toNat + 40 ≤ (saveBase a.b + BitVec.ofNat 64 (8*j)).toNat := by
  rw [save_address e j hj]
  have h := e.geometry.frameValid
  change (a.b.fp os.profile).toNat + Registered.frame os.profile ≤ 2^64 at h
  rw [show Registered.frame os.profile = 72 by cases os <;> rfl] at h
  unfold saveBase
  rw [frame_eq _ os,BitVec.toNat_add,show (40 : Address).toNat = 40 by rfl]
  omega

structure Active (a : Invocation os) (s : Cpu) (pc : Nat) : Prop extends Ready a s pc where
  savedCount : wordAt (bytes s.mem) (frameBase a.b) = BitVec.ofNat 64 a.x.request.count

def gateLog (p : Buffers) : List Event :=
  [⟨p.entry + 33, 4, [(.write, frameBase p,8)]⟩,
   ⟨p.entry + 37, 7, []⟩,
   ⟨p.entry + 44, 6, []⟩]

theorem gate (e : Loaded load a) (c : Ready a s 33) :
    ∃ z, Runs a (gateLog a.b) s z ∧ Active a z (if 4080 < a.x.request.count then 240 else 50) := by
  have p := c.here
  have cell : Cell os.profile a.b (frameBase a.b) :=
    e.geometry.cell (d := 0) (by rw [frame_eq _ os];exact (BitVec.add_zero _).symm)
      (by cases os <;> decide) (by decide)
  let u13 := op48891424 s
  have store : u13.mem = s.mem.writeSize .q (frameBase a.b) (BitVec.ofNat 64 a.x.request.count) := by
    unfold u13 op48891424
    dsimp only
    rw [c.sp,c.count,show ∀ x : Address, x+0=x from fun _ => BitVec.add_zero _]
  obtain ⟨frame,mem⟩ := store_at e p.frame (.inr cell.write) store
  have bank : Spill (saveBase a.b) (saved a) (bytes u13.mem) := by
    rw [mem]
    apply c.bank.keep
    intro k hk
    exact wordPreserved _ _ _ _ (.inl (by have := save_low e k hk;omega))
  have p13 : At a u13 37 := by
    refine ⟨?_,p.live,frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have r12 := site12 e p
  simp only [observe,p.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,
    show ∀ x : Address, x+0=x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at r12
  let u14 := op4881faf00f0000 u13
  have r13 := site13 e p13
  have p14 : At a u14 44 := by
    refine ⟨?_,p13.live,p13.frame⟩
    change u13.rip + 7 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  have run := r13
  simp only [observe,p13.pc,List.cons_append,List.nil_append] at run
  have r := site14 e p14
  have cond : Cc.a.eval u14.flags = decide (4080 < a.x.request.count) := by
    change Cc.a.eval (Flags.sub .q s.regs.rdx 4080 s.flags) = _
    rw [unsignedHi,c.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (count_lt e)]
    rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 4080 < a.x.request.count then 240 else 50)
  let z := {u14 with rip := dest}
  have jump : op0f87be000000 u14 = z := by
    unfold op0f87be000000 z dest
    rw [cond,p14.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 44#64 + 6 + 190 = a.b.entry + BitVec.ofNat 64 240 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 240 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p14.pc] at r
  refine ⟨z,r12.append (run.append r),⟨⟨⟨rfl,p14.live,p14.frame⟩,c.sp,bank,c.ambient,c.r14,c.r15⟩,
    ?_,c.state,c.msg,c.slot,c.tls,c.count⟩,?_⟩
  · change View a.b (bytes u13.mem) _
    rw [mem];exact c.view.stack e.geometry cell.read _
  · change wordAt (bytes u13.mem) _ = _
    rw [mem,wordWritten]

end Quic.CryptoOut.X86_64
