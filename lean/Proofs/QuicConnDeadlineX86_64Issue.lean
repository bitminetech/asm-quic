import Proofs.QuicCloseTimerX86_64Prefix
import Proofs.QuicSlotX86Integration
import Proofs.QuicConnDeadlineX86_64Save
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)

set_option linter.unusedSimpArgs false
theorem mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

def launch (d : Data p) (j : Fin 8) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := d.candidate p j,rsi := d.wake,rsp := d.base}, rip := d.target,mem := s.mem.writeSize .q d.base (d.resume p j)}

theorem pushFrame (c : Call os) (s : Cpu) (j : Fin 8) :
    MemoryFrame (Region.mk c.d.base 8).Contains s.mem (launch c.d j s).mem := by
  have h : (Region.mk c.d.base 8).Valid := by
    have ht := c.loans.stack
    have size : c.d.stack.size = 56 := by cases os <;> rfl
    change c.d.base.toNat+8 ≤ 2^64;omega
  exact MemoryFrame.word _ _ _ (fun _ hi => member h hi)

theorem preservedLaunch {prior pc : Address} (k : Flow c s pc prior) (j : Fin 8) :
    Preserved c (launch c.d j s) := by
  have f := pushFrame c s j
  have same (i : Nat) (hi : 8 ≤ i) (small : i+8 ≤ 56) :
      (launch c.d j s).mem.readSize .q (atByte c.d.base i) = s.mem.readSize .q (atByte c.d.base i) := by
    apply f.read64
    intro b hb
    unfold atByte
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have ht : c.d.base.toNat + 56 < 2^64 := by
      have h := c.loans.stack
      cases os <;> exact h
    change ¬ (c.d.base.toNat ≤ (atByte c.d.base (i+b)).toNat ∧ (atByte c.d.base (i+b)).toNat < c.d.base.toNat+8)
    rw [disp (by omega)];omega
  refine ⟨k.mem.trans (f.weaken ?_),k.live,k.conn,k.node,k.wake,k.ambient,k.r13,k.r14,k.r15,
    (same 24 (by decide) (by decide)).trans k.savedr12,(same 32 (by decide) (by decide)).trans k.savedrbp,
    (same 40 (by decide) (by decide)).trans k.savedrbx,(same 48 (by decide) (by decide)).trans k.savedret⟩
  intro x hx
  exact .inl ⟨hx.1,Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by cases os <;> change 8 ≤ 48 <;> decide) _)⟩

theorem firstCell (c : Call os) : Within ⟨c.d.base,8⟩ c.d.stack := by
  have size : c.d.stack.size = 56 := by cases os <;> rfl
  simpa [atByte] using portion c.loans.stackOk (i := 0) (n := 8) (by rw [size];decide)

theorem issue (j : Fin 8) (i : Nat) (ea : Ea) (len : Nat) (delta : Val)
    (hi : i+2 < encodings.length)
    (arg : inst ⟨i,by omega⟩ = ⟨.lea .q .rdi ea,len⟩)
    (mov : inst ⟨i+1,by omega⟩ = ⟨.mov .q (.reg .rsi) (.reg .r12),3⟩)
    (br : inst ⟨i+2,hi⟩ = ⟨.call (.rel delta),5⟩)
    (inc : off ⟨i,by omega⟩ + len = off ⟨i+1,by omega⟩)
    (inc' : off ⟨i+1,by omega⟩ + 3 = off ⟨i+2,hi⟩)
    (toPC : c.d.resume os.profile j + delta = c.d.target)
    (link : addr c.d.entry (off ⟨i+2,hi⟩) + 5 = c.d.resume os.profile j)
    (obs : (block c.d.toArgs j.val).drop (if j.val = 7 then 4 else 0) =
      [(addr c.d.entry (off ⟨i,by omega⟩),none,none),(addr c.d.entry (off ⟨i+1,by omega⟩),none,none),
        (addr c.d.entry (off ⟨i+2,hi⟩),none,some (c.d.base,8))])
    {time prior : Address}
    (k : Flow c s (addr c.d.entry (off ⟨i,by omega⟩)) prior)
    (free : ea.lock = false)
    (ptr : ea.offset s (s.rip + BitVec.ofNat 64 len) = c.d.candidate os.profile j)
    (word : s.mem.readSize .q (c.d.candidate os.profile j) = time)
    (sep : (Region.mk c.d.base 8).Disjoint ⟨c.d.candidate os.profile j,8⟩) :
    ∃ t, Route c s ((block c.d.toArgs j.val).drop (if j.val = 7 then 4 else 0) ++ c.d.events os.profile j time prior) t ∧
      Back c t (c.d.resume os.profile j) (WakeAt.deadline time prior) := by
  let a := {s with regs := {s.regs with rdi := c.d.candidate os.profile j},rip := s.rip + BitVec.ofNat 64 len}
  let b := {a with regs := {a.regs with rsi := c.d.wake},rip := a.rip + 3}
  have p : a.rip = addr c.d.entry (off ⟨i+1,by omega⟩) := by
    change s.rip + BitVec.ofNat 64 len = _
    rw [k.pc,← inc];simp [addr,BitVec.ofNat_add,BitVec.add_assoc]
  have q : b.rip = addr c.d.entry (off ⟨i+2,hi⟩) := by
    change a.rip + 3 = _
    rw [p,← inc'];simp [addr,BitVec.ofNat_add,BitVec.add_assoc]
  have x : Route c s [(addr c.d.entry (off ⟨i,by omega⟩),none,none)] a := by
    refine quiet (i := i) (by omega) k.pc k.live k.mem arg rfl ?_
    simp [a,step,Cpu.stopped,k.live,Cpu.setReg,Cpu.setRip,Value.writeView,Regs.set,
      Value.trunc,Size.mask,mask,free,ptr]
  have y : Route c a [(addr c.d.entry (off ⟨i+1,by omega⟩),none,none)] b := by
    refine quiet (i := i+1) (by omega) p k.live k.mem mov rfl ?_
    have live : a.ms = none := k.live
    have wakeReg : a.regs.r12 = c.d.wake := k.wake
    simp [b,wellFormed2,Operand.isMem,step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Cpu.setReg,Cpu.writeOperand,Cpu.setRip,
      Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,wakeReg]
  have z : Route c b [(addr c.d.entry (off ⟨i+2,hi⟩),none,some (c.d.base,8))] (launch c.d j s) := by
    have sp : b.regs.rsp - 8#64 = c.d.base := by change s.regs.rsp - 8 = _;rw [k.sp];bv_omega
    refine tick (i := i+2) hi q k.live k.mem br ?_ ?_ (fun _ _ h => by cases h) ?_
    · change (b.rip,none,some (b.regs.rsp-8#64,8)) = (_ : Obs);rw [q,sp]
    · have canon : canonical c.d.target = true := c.canon c.d.child (by simp [Data.texts]) _
        ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by cases os <;> change 0 < 14 <;> decide)⟩
      have next : b.rip + 5#64 = c.d.resume os.profile j := q ▸ link
      rw [CloseTimer.X86_64.call_effect b delta k.live (by rw [next,toPC]; exact canon),next,toPC]
      simp [Size.bytes,Cpu.push,Cpu.setReg,Cpu.setRip,Cpu.writeMem,Value.writeView,Regs.set,
        Regs.get,Value.trunc,Size.mask,mask,sp] <;> rfl
    · intro v w h;cases h
      exact ⟨Nat.le_refl _,Nat.add_le_add_left (by cases os <;> change 8 ≤ 48 <;> decide) _⟩
  have df : s.flags.df = false := (congrArg Prod.fst k.ambient).trans c.direction
  have mem := pushFrame c s j
  have pre := preservedLaunch k j
  have ready : Ready c j time prior (launch c.d j s) := by
    refine ⟨pre.mem,rfl,k.live,rfl,Slot.X86_64.roundtrip_readSize_writeSize_q s.mem c.d.base (c.d.resume os.profile j),df,rfl,rfl,?_,?_⟩
    · exact (mem.read64 _ (fun _ hi bad => sep _ bad (member (c.loans.candidate j).2.1 hi))).trans word
    · exact (mem.read64 _ (fun _ hi bad => c.loans.output _ (by simp [Data.inputs])
        _ (member c.loans.wake hi) ((firstCell c).sub bad))).trans k.current
  obtain ⟨t,path,back⟩ := callWake ready pre
  rw [obs]
  exact ⟨t,.append (.cons x (.cons y z)) path,back⟩

end Quic.ConnDeadline.X86_64
