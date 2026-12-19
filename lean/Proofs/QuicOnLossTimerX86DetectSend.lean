import Proofs.QuicOnLossTimerX86ReturnEnd
import Proofs.QuicOnLossTimerDetectorGeometry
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

structure DetectStart (a : Invocation os) (q : Space) (s : Cpu) : Prop where
  framed : Framed a s
  pc : s.rip = a.b.child .detect
  link : s.mem.readSize .q s.regs.rsp = a.b.resume os.profile 1
  sp : s.regs.rsp = a.b.childSP os.profile
  running : s.ms = none
  clear : s.flags.df = false
  conn : s.regs.rdi = a.b.state
  arg : s.regs.rsi = a.b.work os.profile
  args : DetectArgs os.profile a.b q (original a) (bytes s.mem)

structure DetectSaved (a : Invocation os) (s : Cpu) : Prop where
  bank : Saved a (bytes s.mem)
  state : s.regs.r15 = a.b.state
  conn : s.regs.rbx = a.b.connection
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial


def detectSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 88, 3, []⟩,
   ⟨p.entry + 91, 3, []⟩,
   ⟨p.entry + 94, 5, [(.write, frameBase p + 32,8)]⟩,
   ⟨p.entry + 99, 5, [(.write, frameBase p + 40,8)]⟩,
   ⟨p.entry + 104, 3, []⟩,
   ⟨p.entry + 107, 5, []⟩,
   ⟨p.entry + 112, 5, [(.write, frameBase p - 8,8)]⟩]

theorem detectSendScope (e : Loaded load a) :
    Scoped os.profile a.b (detectSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 88) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 91) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 94) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 32,8) from .inr (frameStore e 32 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 99) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 40,8) from .inr (frameStore e 40 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 104) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 107) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 112) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b - 8,8) from .inr (callWord e).write))) ?_
  exact Scoped.empty

theorem detectSend (e : Loaded load a) (entry : canonical (a.b.child .detect) = true)
    (h : Scan a s 88 3 (some q)) :
    ∃ t, Runs a (detectSendLog a.b) s t ∧ DetectStart a q t ∧ DetectSaved a t := by
  have c := h.ready
  have g := e.geometry
  let x := BitVec.ofNat 64 a.b.conn
  have low := g.work
  have high := g.workNext
  have index := h.lead.chosen q rfl
  have offset : a.b.connection - a.b.state = x := by unfold Buffers.connection x;bv_omega
  have p := c.here
  let u29 := op4889d8 s
  have r28 := site28 e p
  have p29 : At a u29 91 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u30 := op4c29f8 u29
  have r29 := site29 e p29
  have p30 : At a u30 94 := by
    refine ⟨?_,p29.live,p29.frame⟩
    change u29.rip + 3 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have addr : s.regs.rsp + 32 = a.b.work os.profile := by rw [c.sp,workAddr]
  have value : s.regs.rbx - s.regs.r15 = x := by
    rw [c.conn,c.state,offset]

  let u31 := op4889442420 u30
  have r30 := site30 e p30
  have saved : u31.mem = s.mem.writeSize .q (a.b.work os.profile) x := by
    change s.mem.writeSize .q (s.regs.rsp + 32) (s.regs.rbx - s.regs.r15) = _
    rw [addr,value]
  obtain ⟨f0,b0⟩ := store_at e p.frame (.inr low.write) saved
  have p31 : At a u31 99 := by
    refine ⟨?_,p.live,f0⟩
    change u30.rip + 5 = _
    rw [p30.pc,BitVec.add_assoc];rfl
  let u32 := op4c896c2428 u31
  have r31 := site31 e p31
  have saved' : u32.mem = u31.mem.writeSize .q (a.b.work os.profile + 8) q.id := by
    change u31.mem.writeSize .q (s.regs.rsp + 40) (s.regs.r13) = _
    rw [c.sp,← nextAddr,index]
  obtain ⟨fr,b1⟩ := store_at e f0 (.inr high.write) saved'
  have p32 : At a u32 104 := by
    refine ⟨?_,p.live,fr⟩
    change u31.rip + 5 = _
    rw [p31.pc,BitVec.add_assoc];rfl
  let u33 := op4c89ff u32
  have r32 := site32 e p32
  have p33 : At a u33 107 := by
    refine ⟨?_,p32.live,p32.frame⟩
    change u32.rip + 3 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  let u34 := op488d742420 u33
  have r33 := site33 e p33
  have p34 : At a u34 112 := by
    refine ⟨?_,p33.live,p33.frame⟩
    change u33.rip + 5 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  let t := ope84bfaffff u34
  have bank := (Saved.store c.bank e (localWork e) x).store e (localNext e) q.id
  have view := (c.view.stack g low.read x).stack g high.read q.id
  have apart : (a.b.work os.profile).toNat + 8 ≤ (a.b.work os.profile + 8).toNat := by
    rw [g.work_nat,g.next_nat];omega
  rw [b0] at b1
  have target : u34.rip+5+(-1461) = a.b.child .detect := by
    rw [p34.pc];exact target1 e
  have r34 := site34 e p34 (by rw [target];exact entry)
  have link : u34.rip+5 = a.b.resume os.profile 1 := by
    rw [p34.pc,resume1,BitVec.add_assoc];rfl
  have cell := callWord e
  have stk : u34.regs.rsp = frameBase a.b := c.sp
  have ptr : t.regs.rsp = frameBase a.b-8 := by change u34.regs.rsp-8 = _;rw [stk]
  have outMem : t.mem = u34.mem.writeSize .q (frameBase a.b-8) (a.b.resume os.profile 1) := by
    change u34.mem.writeSize .q (u34.regs.rsp-8) (u34.rip+5) = _
    rw [stk,link]
  obtain ⟨fr1,b2⟩ := store_at e p34.frame (.inr cell.write) outMem
  change bytes t.mem = written (bytes u32.mem) _ _ at b2
  rw [b1] at b2
  have bank1 := bank.store e (callLocal e) (a.b.resume os.profile 1)
  have view1 := view.stack g cell.read (a.b.resume os.profile 1)
  rw [←b2] at bank1 view1
  have run := r28.append (r29.append (r30.append (r31.append (r32.append (r33.append (r34))))))
  have stack : u30.regs.rsp = frameBase a.b := c.sp
  have stack' : u31.regs.rsp = frameBase a.b := c.sp
  simp only [observe,p.pc,p29.pc,p30.pc,p31.pc,p32.pc,p33.pc,p34.pc,Ea.addr,Ea.offset,
    Regs.get,Size.bytes,stack,stack',stk,List.cons_append,List.nil_append,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
  have below := callBelow e
  have far : (frameBase a.b).toNat + 8 ≤ (a.b.work os.profile).toNat := by
    rw [g.work_nat,frame_eq _ os,show workOffset os.profile = 32 by cases os <;> rfl];omega
  refine ⟨t,run,⟨fr1,target,?_,?_,p.live,?_,c.state,?_,⟨view1,?_,?_⟩⟩,
    ⟨bank1,c.state,c.conn,c.ambient⟩⟩
  · rw [ptr,read_word _ _ cell.fit,b2,wordWritten]
  · rw [ptr,Buffers.childSP,frame_eq _ os,show os.profile.stack = 8 by cases os <;> rfl];rfl
  · exact (congrArg Prod.fst c.ambient).trans e.direction
  · exact addr
  · rw [b2,wordPreserved _ _ _ _ (.inl (by omega)),wordPreserved _ _ _ _ (.inr apart),wordWritten]
  · rw [b2,wordPreserved _ _ _ _ (.inl (by omega)),wordWritten]

end Quic.OnLossTimer.X86_64
