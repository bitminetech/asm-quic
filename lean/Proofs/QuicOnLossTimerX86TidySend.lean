import Proofs.QuicOnLossTimerX86DetectWalk
import Proofs.QuicOnLossTimerTrimFacts
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat}

structure TidyStart (a : Invocation os) (r : Ring) (n : Nat) (m : Bytes) (s : Cpu) : Prop where
  framed : Framed a s
  pc : s.rip = a.b.child .tidy
  link : s.mem.readSize .q s.regs.rsp = a.b.resume os.profile 2
  sp : s.regs.rsp = a.b.childSP os.profile
  running : s.ms = none
  clear : s.flags.df = false
  metadata : s.regs.rdi = a.b.connection + 2200
  records : s.regs.rsi = recordBase a.b r
  view : View a.b (bytes s.mem) m
  shape : RingShape a.b r n (nodeData a.b m)

def tidySendLog (p : Buffers) : List Event :=
  [⟨p.entry + 117, 7, []⟩,
   ⟨p.entry + 124, 7, [(.read, p.connection + 2192,8)]⟩,
   ⟨p.entry + 131, 3, []⟩,
   ⟨p.entry + 134, 5, [(.write, frameBase p - 8,8)]⟩]

theorem tidySendScope (e : Loaded load a) :
    Scoped os.profile a.b (tidySendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 117) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 124) (w := 7) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.connection + 2192,8) from .inr (.inl (g.connWord (off := 2192) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 131) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 134) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b - 8,8) from .inr (callWord e).write))) ?_
  exact Scoped.empty

theorem tidySendPath (e : Loaded load a) (entry : canonical (a.b.child .tidy) = true)
    (c : Detected a s r n) :
    Runs a (tidySendLog a.b) s (ope8f5f1ffff (op4c01fe (op488bb390080000 (op488dbb98080000 s)))) := by
  have p := c.here
  let u36 := op488dbb98080000 s
  have r35 := site35 e p
  have p36 : At a u36 124 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u37 := op488bb390080000 u36
  have r36 := site36 e p36
  have p37 : At a u37 131 := by
    refine ⟨?_,p36.live,p36.frame⟩
    change u36.rip + 7 = _
    rw [p36.pc,BitVec.add_assoc]
    rfl
  let u38 := op4c01fe u37
  have r37 := site37 e p37
  have p38 : At a u38 134 := by
    refine ⟨?_,p37.live,p37.frame⟩
    change u37.rip + 3 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  let t := ope8f5f1ffff u38
  have target : u38.rip+5+(-3595) = a.b.child .tidy := by
    rw [p38.pc];exact target2 e
  have r38 := site38 e p38 (by rw [target];exact entry)
  have stk : u38.regs.rsp = frameBase a.b := c.sp
  have run := r35.append (r36.append (r37.append (r38)))
  have conn : u36.regs.rbx = a.b.connection := c.conn
  simp only [observe,p.pc,p36.pc,p37.pc,p38.pc,Ea.addr,Ea.offset,
    Regs.get,Size.bytes,conn,stk,List.cons_append,List.nil_append,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
  have parsed : Runs a (tidySendLog a.b) s t := by
    unfold tidySendLog
    exact run
  exact parsed

theorem tidyPush (e : Loaded load a) {u38 : Cpu}
    (p38 : At a u38 134) (stk : u38.regs.rsp = frameBase a.b)
    (ptr0 : u38.regs.rdi = a.b.connection + 2200)
    (ptr1 : u38.regs.rsi = recordBase a.b r)
    (shape : RingShape a.b r n (nodeData a.b (bytes u38.mem)))
    (keep : DetectSaved a u38) :
    TidyStart a r n (bytes u38.mem) (ope8f5f1ffff u38) ∧ DetectSaved a (ope8f5f1ffff u38) := by
  have g := e.geometry
  let t := ope8f5f1ffff u38
  have target : u38.rip+5+(-3595) = a.b.child .tidy := by
    rw [p38.pc];exact target2 e
  have view : View a.b (bytes u38.mem) (bytes u38.mem) := fun _ _ => rfl
  have bank : Saved a (bytes u38.mem) := keep.bank
  have link : u38.rip+5 = a.b.resume os.profile 2 := by
    rw [p38.pc,resume2,BitVec.add_assoc];rfl
  have cell := callWord e
  have ptr : t.regs.rsp = frameBase a.b-8 := by change u38.regs.rsp-8 = _;rw [stk]
  have outMem : t.mem = u38.mem.writeSize .q (frameBase a.b-8) (a.b.resume os.profile 2) := by
    change u38.mem.writeSize .q (u38.regs.rsp-8) (u38.rip+5) = _
    rw [stk,link]
  obtain ⟨fr1,b2⟩ := store_at e p38.frame (.inr cell.write) outMem
  change bytes t.mem = written (bytes u38.mem) _ _ at b2
  have bank1 := bank.store e (callLocal e) (a.b.resume os.profile 2)
  have view1 := view.stack g cell.read (a.b.resume os.profile 2)
  rw [←b2] at bank1 view1
  refine ⟨⟨fr1,target,?_,?_,p38.live,?_,ptr0,ptr1,view1,shape⟩,
    ⟨bank1,keep.state,keep.conn,keep.ambient⟩⟩
  · rw [ptr,read_word _ _ cell.fit,b2,wordWritten]
  · rw [ptr,Buffers.childSP,frame_eq _ os,show os.profile.stack = 8 by cases os <;> rfl];rfl
  · exact (congrArg Prod.fst keep.ambient).trans e.direction

theorem tidyRecords (e : Loaded load a) (c : Detected a s r n) :
    s.mem.readSize .q (s.regs.rbx+2192) + s.regs.r15 = recordBase a.b r := by
  have g := e.geometry
  have area := g.connWord (off := 2192) (by decide)
  have fit : (a.b.connection + 2192).toNat + 8 ≤ 2^64 := subvalid g.state area
  have val := (c.shape.words g).1
  rw [c.conn,c.state,read_word _ _ fit,val,BitVec.add_comm];rfl

theorem tidyAddKeep (u : Cpu) :
    HeapFree.X86_64.ambient (op4c01fe u) = HeapFree.X86_64.ambient u := rfl

theorem setRsi (s : Cpu) (v : Address)
    (h : s.mem.readSize .q (s.regs.rbx + 2192) + s.regs.r15 = v) :
    (op4c01fe (op488bb390080000 (op488dbb98080000 s))).regs.rsi = v := by
  simp only [op4c01fe,op488bb390080000,op488dbb98080000]
  exact h

theorem tidyKeep (h : DetectSaved a s) :
    DetectSaved a (op4c01fe (op488bb390080000 (op488dbb98080000 s))) :=
  ⟨h.bank,h.state,h.conn,(tidyAddKeep (op488bb390080000 (op488dbb98080000 s))).trans h.ambient⟩

theorem tidySend (e : Loaded load a) (entry : canonical (a.b.child .tidy) = true)
    (c : Detected a s r n) :
    ∃ t, Runs a (tidySendLog a.b) s t ∧ TidyStart a r n (bytes s.mem) t ∧ DetectSaved a t := by
  have p := c.here
  let u36 := op488dbb98080000 s
  have p36 : At a u36 124 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u37 := op488bb390080000 u36
  have p37 : At a u37 131 := by
    refine ⟨?_,p36.live,p36.frame⟩
    change u36.rip + 7 = _
    rw [p36.pc,BitVec.add_assoc]
    rfl
  let u38 := op4c01fe u37
  have p38 : At a u38 134 := by
    refine ⟨?_,p37.live,p37.frame⟩
    change u37.rip + 3 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  have stk : u38.regs.rsp = frameBase a.b := c.sp
  have saved : DetectSaved a u38 := by
    apply tidyKeep
    exact ⟨c.bank,c.state,c.conn,c.ambient⟩
  have shape : RingShape a.b r n (nodeData a.b (bytes u38.mem)) := c.shape
  refine ⟨ope8f5f1ffff u38,tidySendPath e entry c,?_⟩
  refine tidyPush (r := r) (n := n) (u38 := u38) e p38 stk ?_ ?_ shape saved
  · exact congrArg (· + 2200) c.conn
  · exact setRsi s (recordBase a.b r) (tidyRecords (s := s) e c)

end Quic.OnLossTimer.X86_64
