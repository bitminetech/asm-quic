import Proofs.QuicHeapAllocARM64Effect
import Proofs.QuicConnDeadlineARM64Save
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)

open Quic.HeapAlloc.ARM64 (addCarry)

def set (s : State) (r : BitVec 5) (v : Address) := (s.writeReg64 (.gpr r) v).advancePC
def launch (d : Data p) (j : Fin 8) (s : State) :=
  let a := set s 0 (d.candidate p j)
  let b := set a 1 d.wake
  (b.writeReg64 .lr (d.resume p j)).setPC d.target

theorem moveReg (base : Address) (s : State) (d r : BitVec 5) :
    (program base).evalInst (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr r) .LSL 0) s =
    set s d (reg s r) := by
  simp [Program.evalInst,execInstWithSvc,evalLogical,shiftVal,shift64,
    State.readReg,State.readReg64,State.writeReg,set,reg]

theorem nextPC (i : Nat) (a : Address) : address a i + 4 = address a (i+1) := by
  simp only [address, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem preservedLaunch {prior pc : Address} (k : Flow c s pc prior) (j : Fin 8) :
    Preserved c (launch c.d j s) := by
  refine ⟨k.mem,k.live,k.conn,k.node,k.wake,k.vector,k.saved18,?_,k.saved29,k.saved30,
    k.saved19,k.saved20,k.saved21,k.saved22⟩
  intro r high n m
  have a : r ≠ 0 := by intro e;subst r;contradiction
  have b : r ≠ 1 := by intro e;subst r;contradiction
  have na : r ≠ 0#5 := a
  have nb : r ≠ 1#5 := b
  have nm : r ≠ 30#5 := m
  simp [launch,set,State.setPC,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
    na,nb,nm]
  exact k.high r high n m

theorem issue (j : Fin 8) (i : Nat) (src : Reg) (imm : BitVec 12) (delta : Address)
    (hi : i+2 < words.length)
    (arg : instruction i = .addSubImm .W64 .ADD (.gpr 0) src imm false)
    (mov : instruction (i+1) = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0)
    (br : instruction (i+2) = .bl delta)
    (toPC : address c.d.entry (i+2) + delta = c.d.target)
    (link : address c.d.entry (i+3) = c.d.resume os.profile j)
    (obs : (block c.d.toArgs j.val).drop (if j.val = 7 then 6 else 0) = [i,i+1,i+2].map (fun x => (address c.d.entry x,none,none)))
    {time prior : Address}
    (k : Flow c s (address c.d.entry i) prior)
    (ptr : s.readReg64 src + imm.zeroExtend 64 = c.d.candidate os.profile j)
    (word : s.mem.read64 (c.d.candidate os.profile j) = time) :
    ∃ t, Route c s ((block c.d.toArgs j.val).drop (if j.val = 7 then 6 else 0) ++ c.d.events os.profile j time prior) t ∧
      Back c t (address c.d.entry (i+3)) (WakeAt.deadline time prior) := by
  let a := set s 0 (c.d.candidate os.profile j)
  let b := set a 1 c.d.wake
  have p : a.pc = address c.d.entry (i+1) := by
    change s.pc+4 = _;rw [k.pc,nextPC]
  have q : b.pc = address c.d.entry (i+2) := by
    change a.pc+4 = _;rw [p,nextPC]
  have x : Route c s [(address c.d.entry i,none,none)] a := by
    refine quiet (i := i) (by omega) k.pc k.live k.mem arg rfl ?_
    change set s 0 (AddWithCarry64 (s.readReg64 src) (imm.zeroExtend 64) false).1 = _
    rw [addCarry,ptr]
  have y : Route c a [(address c.d.entry (i+1),none,none)] b := by
    refine quiet (i := i+1) (by omega) p k.live k.mem mov rfl ?_
    rw [moveReg,show reg a 21 = c.d.wake from k.wake]
  have z : Route c b [(address c.d.entry (i+2),none,none)] (launch c.d j s) := by
    refine quiet (i := i+2) hi q k.live k.mem br rfl ?_
    change (b.writeReg64 .lr (b.pc+4)).setPC (b.pc+delta) = _
    rw [q,toPC,nextPC,link];rfl
  have ready : Ready c j time prior (launch c.d j s) :=
    ⟨k.mem,rfl,k.live,k.sp,rfl,rfl,rfl,word,k.current⟩
  obtain ⟨t,path,back⟩ := callWake ready (preservedLaunch k j)
  rw [link,obs]
  exact ⟨t,.append (.cons x (.cons y z)) path,back⟩

end Quic.ConnDeadline.ARM64
