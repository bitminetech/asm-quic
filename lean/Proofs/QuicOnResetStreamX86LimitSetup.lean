import Proofs.QuicOnResetStreamX86Guard
import Proofs.QuicOnResetStreamLimitWords


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem limit_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 55 + 5 + (-844) = (buffers a).limitsEntry := by
  have h := call_target e e.link.limits (-784) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.limits.symm

theorem limit_canonical (e : Loaded load a) : canonical a.b.limitsEntry = true := by
  exact (e.executable _ ⟨body os.profile a.b .limits,
    List.getElem_mem _, body_entry os.profile a.b .limits⟩).2

theorem Framed.requestSame (e : Loaded load a) (f : Framed a s) :
    InputSame a.b (bytes s.mem) (original a) :=
  fun v h => f.outside v (e.geometry.eventProtected h)

structure Limiting (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  r13 : s.regs.r13 = a.initial.regs.r13
  r14 : s.regs.r14 = a.initial.regs.r14
  r15 : s.regs.r15 = a.initial.regs.r15
  sp : s.regs.rsp = a.b.childSP os.profile
  state : s.regs.rbx = a.b.state
  output : s.regs.rbp = a.b.output
  inputAddr : s.regs.r12 = a.b.request
  pc : s.rip = a.b.limitsEntry
  link : s.mem.readSize .q s.regs.rsp = a.b.limitsResume os.profile
  slot : s.regs.rdi = pointer a.input
  owner : s.regs.rsi = connection a.input
  receive : s.regs.rdx = a.b.request + 24
  dest : s.regs.rcx = a.b.output
  offsetWord : wordAt (bytes s.mem) (a.b.output+8) = wordAt m (a.b.output+8)

def prepareLog (p : Buffers) : List Event :=
  [⟨p.entry + 40, 4, [(.read,p.request,8)]⟩,
   ⟨p.entry + 44, 3, []⟩,
   ⟨p.entry + 47, 5, []⟩,
   ⟨p.entry + 52, 3, []⟩,
   ⟨p.entry + 55, 5, [(.write,frameBase p - 8,8)]⟩]

theorem prepare (e : Loaded load a) (k : Guarded a s 40) :
    ∃ t, Runs a (prepareLog (buffers a)) s t ∧ Limiting a (bytes s.mem) t := by
  have c := k.base
  have pc := k.pc
  have g := e.geometry
  have fit := subvalid g.event g.requestWords.1
  have read := (Framed.requestSame e c.frame).connWord a.input g
  have p13 := c.atPC (off := 40) pc
  let u14 := op498b3424 s
  have r13 := site13 e p13
  have p14 : At a u14 44 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  let u15 := op4801de u14
  have r14 := site14 e p14
  have p15 : At a u15 47 := by
    refine ⟨?_,c.live,c.frame⟩
    change u14.rip + 3 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  let u16 := op498d542418 u15
  have r15 := site15 e p15
  have p16 : At a u16 52 := by
    refine ⟨?_,c.live,c.frame⟩
    change u15.rip + 5 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  let u17 := op4889e9 u16
  have r16 := site16 e p16
  have p17 : At a u17 55 := by
    refine ⟨?_,c.live,c.frame⟩
    change u16.rip + 3 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  have r17 := site17 e p17 (by rw [p17.pc,limit_target e]; exact limit_canonical e)
  let t := ope8b4fcffff u17
  have target : t.rip = a.b.limitsEntry := by
    unfold t ope8b4fcffff; dsimp only
    rw [p17.pc]; exact limit_target e
  have resume : u17.rip + 5 = a.b.limitsResume os.profile := by
    rw [p17.pc,BitVec.add_assoc]
    cases os <;> rfl
  have owner : t.regs.rsi = connection a.input := by
    change s.mem.readSize .q (s.regs.r12 + 0) + s.regs.rbx = _
    rw [k.state,k.inputAddr,show a.b.request + 0 = a.b.request by bv_omega,read_word _ _ fit,read,BitVec.add_comm]
    rfl
  have receive : t.regs.rdx = a.b.request + 24 := by
    change s.regs.r12 + 24 = _
    rw [k.inputAddr]
  have run := ((((r13.append r14).append r15).append r16).append r17)
  have ctl : Control a (bytes s.mem) u17 := ⟨c.sp,c.frame,c.view,c.spill⟩
  obtain ⟨frame,view',spill',link,stored⟩ := nested_return e ctl (t := t) (a.b.limitsResume os.profile)
    (by rw [← resume]; rfl)
  refine ⟨t,?_,frame,view',spill',c.live,c.ambient,c.r13,c.r14,c.r15,
    congrArg (· - 8) c.sp |>.trans (child_stack a),k.state,k.output,k.inputAddr,
    target,?_,k.ptr,owner,receive,k.output,?_⟩
  · have req : s.regs.r12 = (buffers a).request := k.inputAddr
    have sp' : u17.regs.rsp = frameBase (buffers a) := c.sp
    simp only [observe,List.cons_append,List.nil_append,p13.pc,p14.pc,p15.pc,p16.pc,p17.pc,
      Ea.addr,Ea.offset,Regs.get,req,sp',show (buffers a).request + 0 = (buffers a).request by bv_omega,
      Bool.false_eq_true,if_false] at run
    exact run
  · change t.mem.readSize .q (s.regs.rsp-8) = _
    rw [c.sp]; exact link
  · rw [stored]
    apply wordPreserved
    let v := frameBase (buffers a)-8
    let x := a.b.output+8
    have stk : inside (a.b.stack os.profile) v 8 := (nested_cell e).1.read
    have ans : inside a.b.answer x 8 := g.answerWords.2.1
    have sep := g.answerApart (r := a.b.stack os.profile) (by simp)
    by_cases lower : v.toNat ≤ x.toNat
    · left; apply Nat.le_of_not_lt
      intro hit
      exact sep x (submem ans ⟨Nat.le_refl _,by change x.toNat < x.toNat+8; omega⟩)
        (submem stk ⟨lower,hit⟩)
    · right; apply Nat.le_of_not_lt
      intro hit
      exact sep v (submem ans ⟨Nat.le_of_not_le lower,hit⟩)
        (submem stk ⟨Nat.le_refl _,by change v.toNat < v.toNat+8; omega⟩)

end Quic.OnResetStream.X86_64
