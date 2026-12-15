import Proofs.QuicOnCloseX86_64Forward

namespace Quic.OnClose.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 1650000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
set_option linter.unusedSimpArgs false
theorem endFetch (f : Holds s.mem.read c.d.entry (Linked.text os.profile)) (i : Index) (pc : s.rip = addr c.d.entry (off i)) :
    fetchBody c.d.entry s = some (inst i) := by
  have ptr : s.rip - c.d.entry = BitVec.ofNat 64 (off i) := by rw [pc];unfold addr;bv_omega
  unfold fetchBody
  rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := offsetFits i;omega),findEncoding]
  have img := f
  rw [show Linked.text os.profile = body by cases os <;> rfl] at img
  have same : liveBytes s.mem s.rip (inst i).len = chunk i := by
    apply List.map_congr_left
    intro j hj
    have mem := tableBound i
    have jBound := List.mem_range.mp hj
    have sum : addr (addr c.d.entry (off i)) j = atByte c.d.entry (off i+j) := by
      simp [addr,atByte,BitVec.ofNat_add,BitVec.add_assoc]
    rw [pc,sum,img _ (by omega),getElem!_pos _ _ (by omega)]
  simp only [same,beq_self_eq_true,if_true]

theorem endTick {i : Nat} {op : Instr} {e : Obs} (hi : i < encodings.length)
    (pc : s.rip = addr c.d.entry (off ⟨i,hi⟩)) (live : s.ms = none)
    (f : Holds s.mem.read c.d.entry (Linked.text os.profile)) (decoded : inst ⟨i,hi⟩ = op) (obs : observe s op = e)
    (exec : step op s = t)
    (rd : ∀ a w, e.2.1 = some (a,w) → access c.d c.d.stack a w)
    (wr : ∀ a w, e.2.2 = some (a,w) → access c.d c.d.frame a w) :
    Route c s [e] t := by
  subst t e op
  refine .one ?_ live (endFetch f _ pc) rd wr
  rw [pc]
  exact member (r := c.d.code) (i := off ⟨i,hi⟩)
    (c.loans.text c.d.code (by simp [Data.texts])).1 (by rw [width];exact offsetFits _)

theorem endQuiet {i : Nat} {op : Instr} (hi : i < encodings.length)
    (pc : s.rip = addr c.d.entry (off ⟨i,hi⟩)) (live : s.ms = none)
    (f : Holds s.mem.read c.d.entry (Linked.text os.profile)) (decoded : inst ⟨i,hi⟩ = op)
    (idle : observe s op = (s.rip,none,none)) (exec : step op s = t) :
    Route c s [(addr c.d.entry (off ⟨i,hi⟩),none,none)] t :=
  endTick hi pc live f decoded (idle.trans (by rw [pc])) exec
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

variable (c)
structure Returning (s : Cpu) : Prop where
  image : Holds s.mem.read c.d.entry (Linked.text os.profile)
  live : s.ms = none
  pc : s.rip = c.d.entry+88
  sp : s.regs.rsp = c.d.base
  saved : s.mem.readSize .q (c.d.base+16) = c.s.regs.rbx
  link : s.mem.readSize .q (c.d.base+24) = c.d.ret
  ambient : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s
  regs : ∀ g, HeapAlloc.X86_64.preserved g → g ≠ .rbx → s.regs.get g = c.s.regs.get g
  result : s.regs.rax = 0

def restore (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+16}, flags := Flags.add .q s.regs.rsp 16 s.flags, rip := s.rip+4}
def pop (s : Cpu) : Cpu :=
  {restore s with regs := {(restore s).regs with rsp := c.d.base+24, rbx := c.s.regs.rbx}, rip := c.d.entry+93}
def finish (s : Cpu) : Cpu :=
  {pop c s with regs := {(pop c s).regs with rsp := (pop c s).regs.rsp+8}, rip := c.d.ret}
def ending : List Obs :=
  [(c.d.entry+88,none,none),(c.d.entry+92,some (c.d.base+16,8),none),
    (c.d.entry+93,some (c.d.base+24,8),none)]

theorem popEffect (u : Cpu) (live : u.ms = none) (sp : u.regs.rsp = c.d.base+16#64)
    (pc : u.rip = c.d.entry+92#64) (rb : u.mem.readSize .q (c.d.base+16#64) = c.s.regs.rbx) :
    step ⟨.pop .q (.reg .rbx),1⟩ u =
      {u with regs := {u.regs with rsp := c.d.base+24,rbx := c.s.regs.rbx},rip := c.d.entry+93} := by
  simp [step,Cpu.stopped,live,Op.lockIllegal,Cpu.popValue,Cpu.readMem,Cpu.writeOperand,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,Value.trunc,Size.bytes,Size.mask,mask,Value.writeView,Regs.set,Regs.get,
    pc,sp,rb,BitVec.add_assoc]

theorem retEffect (u : Cpu) (live : u.ms = none) (link : u.mem.readSize .q u.regs.rsp = c.d.ret) :
    step ⟨.ret,1⟩ u = {u with regs := {u.regs with rsp := u.regs.rsp+8},rip := c.d.ret} := by
  have e := Rd8.X86_64.ret u live (link.symm ▸ c.canonicalReturn)
  rw [link] at e;exact e

theorem launchAmbient : HeapFree.X86_64.ambient (launch c) = HeapFree.X86_64.ambient c.s := by
  simp only [HeapFree.X86_64.ambient,launch,outArg,stateArg,handleArg,savedEvent,saveArg,subSp,start,
    Flags.sub,Flags.fromResult]

theorem exitAmbient (s : Cpu) : HeapFree.X86_64.ambient (finish c s) = HeapFree.X86_64.ambient s := by
  simp only [HeapFree.X86_64.ambient,finish,pop,restore,Flags.add,Flags.fromResult]

theorem exitABI (r : Returning c s) : ABI c (finish c s) := by
  refine ⟨r.live,rfl,?_,(exitAmbient c s).trans r.ambient,?_⟩
  · rw [c.sp];rfl
  · intro g hg
    by_cases eq : g = .rbx
    · subst g;rfl
    have same := r.regs g hg eq
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · contradiction
    all_goals exact same

theorem exitRun (r : Returning c s) :
    Route c s (ending c) (finish c s) ∧ ABI c (finish c s) := by
  have f := r.image
  have sp := r.sp
  have rsp : (restore s).regs.rsp = c.d.base+16 := by change s.regs.rsp+16 = _;rw [sp]
  have live := r.live
  have a : Route c s [(c.d.entry+88,none,none)] (restore s) := by
    refine endQuiet (i := 21) (op := ⟨.bin .add .q (.reg .rsp) (.imm 16),4⟩)
      (by decide) r.pc live f rfl rfl ?_
    simp [restore,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,
      Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,mask,Flags.addResult]
  have b : Route c (restore s) [(c.d.entry+92,some (c.d.base+16,8),none)] (pop c s) := by
    have rip : (restore s).rip = c.d.entry+92 := by
      change s.rip+4 = _;rw [r.pc,BitVec.add_assoc];rfl
    have rb : (restore s).mem.readSize .q (c.d.base+16#64) = c.s.regs.rbx :=
      r.saved
    refine endTick (i := 22) (op := ⟨.pop .q (.reg .rbx),1⟩) (by decide) rip live f rfl
      ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change ((restore s).rip,some ((restore s).regs.rsp,8),none) = (_ : Obs)
      rw [rip,rsp]
    · exact popEffect c (restore s) live rsp rip rb
    · intro x w eq
      cases eq
      exact .inl (c.loans.localRead (i := 16) (by cases os <;> decide))
  have d : Route c (pop c s) [(c.d.entry+93,some (c.d.base+24,8),none)] (finish c s) := by
    have link : (pop c s).mem.readSize .q (pop c s).regs.rsp = c.d.ret := by
      change s.mem.readSize .q (atByte c.d.base 24) = _
      exact r.link
    refine endTick (i := 23) (op := ⟨.ret,1⟩) (by decide) rfl live f rfl rfl ?_ ?_
      (fun _ _ bad => by cases bad)
    · exact retEffect c (pop c s) live link
    · intro x w eq;cases eq;exact .inl (c.loans.localRead (i := 24) (by cases os <;> decide))
  exact ⟨.cons a (.cons b d),exitABI c r⟩

end Quic.OnClose.X86_64
