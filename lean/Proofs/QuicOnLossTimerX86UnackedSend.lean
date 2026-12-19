import Proofs.QuicOnLossTimerX86UnackedBack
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

def unackedSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 430, 3, []⟩,
   ⟨p.entry + 433, 3, []⟩,
   ⟨p.entry + 436, 5, [(.write, frameBase p + 32,8)]⟩,
   ⟨p.entry + 441, 5, [(.write, frameBase p + 40,8)]⟩,
   ⟨p.entry + 446, 3, []⟩,
   ⟨p.entry + 449, 5, []⟩,
   ⟨p.entry + 454, 5, []⟩,
   ⟨p.entry + 459, 5, [(.write, frameBase p - 8,8)]⟩]

theorem unackedSendScope (e : Loaded load a) :
    Scoped os.profile a.b (unackedSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 430) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 433) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 436) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 32,8) from .inr (frameStore e 32 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 441) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 40,8) from .inr (frameStore e 40 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 446) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 449) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 454) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 459) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b - 8,8) from .inr (callWord e).write))) ?_
  exact Scoped.empty

theorem unackedSend (e : Loaded load a) (z : UnackedEnv a)
    (h : Pending a q 430 (posted a.b (original a) q) s) :
    ∃ t, Runs a (unackedSendLog a.b) s t ∧ UnackedStart a q t ∧ UnackedSaved a q t := by
  have c := h.current
  have g := e.geometry
  let x := BitVec.ofNat 64 a.b.conn
  have low := g.work
  have high := g.workNext
  have index := h.index
  have offset : a.b.connection - a.b.state = x := by unfold Buffers.connection x;bv_omega
  have p := c.here
  let u110 := op4889d8 s
  have r109 := site109 e p
  have p110 : At a u110 433 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u111 := op4c29f8 u110
  have r110 := site110 e p110
  have p111 : At a u111 436 := by
    refine ⟨?_,p110.live,p110.frame⟩
    change u110.rip + 3 = _
    rw [p110.pc,BitVec.add_assoc]
    rfl
  have addr : s.regs.rsp + 32 = a.b.work os.profile := by rw [c.sp,workAddr]
  have value : s.regs.rbx - s.regs.r15 = x := by
    rw [c.conn,c.state,offset]

  let u112 := op4889442420 u111
  have r111 := site111 e p111
  have saved : u112.mem = s.mem.writeSize .q (a.b.work os.profile) x := by
    change s.mem.writeSize .q (s.regs.rsp + 32) (s.regs.rbx - s.regs.r15) = _
    rw [addr,value]
  obtain ⟨f0,b0⟩ := store_at e p.frame (.inr low.write) saved
  have p112 : At a u112 441 := by
    refine ⟨?_,p.live,f0⟩
    change u111.rip + 5 = _
    rw [p111.pc,BitVec.add_assoc];rfl
  let u113 := op4c896c2428 u112
  have r112 := site112 e p112
  have saved' : u113.mem = u112.mem.writeSize .q (a.b.work os.profile + 8) q.id := by
    change u112.mem.writeSize .q (s.regs.rsp + 40) (s.regs.r13) = _
    rw [c.sp,← nextAddr,index]
  obtain ⟨fr,b1⟩ := store_at e f0 (.inr high.write) saved'
  have p113 : At a u113 446 := by
    refine ⟨?_,p.live,fr⟩
    change u112.rip + 5 = _
    rw [p112.pc,BitVec.add_assoc];rfl
  let u114 := op4c89ff u113
  have r113 := site113 e p113
  have p114 : At a u114 449 := by
    refine ⟨?_,p113.live,p113.frame⟩
    change u113.rip + 3 = _
    rw [p113.pc,BitVec.add_assoc]
    rfl
  let u115 := op488d742420 u114
  have r114 := site114 e p114
  have p115 : At a u115 454 := by
    refine ⟨?_,p114.live,p114.frame⟩
    change u114.rip + 5 = _
    rw [p114.pc,BitVec.add_assoc]
    rfl
  let u116 := op488d542430 u115
  have r115 := site115 e p115
  have p116 : At a u116 459 := by
    refine ⟨?_,p115.live,p115.frame⟩
    change u115.rip + 5 = _
    rw [p115.pc,BitVec.add_assoc]
    rfl
  let t := ope840000000 u116
  have bank := (Saved.store c.bank e (localWork e) x).store e (localNext e) q.id
  have view := (c.view.stack g low.read x).stack g high.read q.id
  have apart : (a.b.work os.profile).toNat + 8 ≤ (a.b.work os.profile + 8).toNat := by
    rw [g.work_nat,g.next_nat];omega
  rw [b0] at b1
  have target : u116.rip+5+(64) = a.b.child .unacked := by
    rw [p116.pc];exact target8 e
  have r116 := site116 e p116 (by
    rw [target]
    exact (z.executable _ (show (unackedCode a.b).Contains (a.b.child .unacked) by
      simp [unackedCode,Region.Contains,CryptoUnacked.x86Image])).2)
  have link : u116.rip+5 = a.b.resume os.profile 8 := by
    rw [p116.pc,resume8,BitVec.add_assoc];rfl
  have cell := callWord e
  have stk : u116.regs.rsp = frameBase a.b := c.sp
  have ptr : t.regs.rsp = frameBase a.b-8 := by change u116.regs.rsp-8 = _;rw [stk]
  have outMem : t.mem = u116.mem.writeSize .q (frameBase a.b-8) (a.b.resume os.profile 8) := by
    change u116.mem.writeSize .q (u116.regs.rsp-8) (u116.rip+5) = _
    rw [stk,link]
  obtain ⟨fr1,b2⟩ := store_at e p116.frame (.inr cell.write) outMem
  change bytes t.mem = written (bytes u113.mem) _ _ at b2
  rw [b1] at b2
  have bank1 := bank.store e (callLocal e) (a.b.resume os.profile 8)
  have view1 := view.stack g cell.read (a.b.resume os.profile 8)
  rw [←b2] at bank1 view1
  have run := r109.append (r110.append (r111.append (r112.append (r113.append (r114.append (r115.append (r116)))))))
  have stack : u111.regs.rsp = frameBase a.b := c.sp
  have stack' : u112.regs.rsp = frameBase a.b := c.sp
  simp only [observe,p.pc,p110.pc,p111.pc,p112.pc,p113.pc,p114.pc,p115.pc,p116.pc,Ea.addr,Ea.offset,
    Regs.get,Size.bytes,stack,stack',stk,List.cons_append,List.nil_append,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
  have below := callBelow e
  have far : (frameBase a.b).toNat + 8 ≤ (a.b.work os.profile).toNat := by
    rw [g.work_nat,frame_eq _ os,show workOffset os.profile = 32 by cases os <;> rfl];omega
  refine ⟨t,run,⟨fr1,target,?_,?_,p.live,?_,c.state,?_,?_,?_,?_,view1⟩,
    ⟨bank1,c.state,c.conn,c.ambient,h.index,?_⟩⟩
  · rw [ptr,read_word _ _ cell.fit,b2,wordWritten]
  · rw [ptr,Buffers.childSP,frame_eq _ os,show os.profile.stack = 8 by cases os <;> rfl];rfl
  · exact (congrArg Prod.fst c.ambient).trans e.direction
  · exact addr
  · change s.regs.rsp + 48 = a.b.pnInput os.profile
    rw [c.sp,pnInputAddr]
  · rw [b2,wordPreserved _ _ _ _ (.inl (by omega)),wordPreserved _ _ _ _ (.inr apart),wordWritten]
  · rw [b2,wordPreserved _ _ _ _ (.inl (by omega)),wordWritten]
  · rw [b2,wordPreserved _ _ _ _ (.inl below),wordPreserved _ _ _ _ (.inr (by omega)),
      wordPreserved _ _ _ _ (.inr far)]
    exact h.saved

end Quic.OnLossTimer.X86_64
