import Proofs.QuicOnLossTimerX86Call
import Proofs.QuicOnLossTimerX86PeriodBack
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

variable {x : Address}

theorem workAddr (os : OS) (b : Buffers) :
    b.work os.profile = frameBase b + 32 := by
  rw [work_eq,← frame_eq _ os]
  cases os <;> rfl

theorem nextAddr (os : OS) (b : Buffers) :
    b.work os.profile + 8 = frameBase b + 40 := by
  rw [workAddr,BitVec.add_assoc];rfl

structure ToPeriod (a : Invocation os) (x : Address) (s t : Cpu) : Prop where
  child : PeriodStart a x t
  anchor : Anchored a t
  keeps : Across s t
  slot : wordAt (bytes t.mem) (frameBase a.b) = wordAt (bytes s.mem) (frameBase a.b)

theorem callBelow (e : Loaded load a) :
    (frameBase a.b - 8).toNat + 8 ≤ (frameBase a.b).toNat := by
  have g := e.geometry
  have fit := g.below
  rw [frame_eq _ os]
  have rel := g.fp_nat
  have len : Registered.frame os.profile = 120 := by cases os <;> rfl
  have borrow : 8 ≤ borrowed os.profile := by cases os <;> decide +kernel
  unfold writable at fit
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 8 ≤ _;omega)]
  change _ - 8 + 8 ≤ _
  omega

def periodSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 230, 3, []⟩,
   ⟨p.entry + 233, 3, []⟩,
   ⟨p.entry + 236, 5, [(.write, frameBase p + 32,8)]⟩,
   ⟨p.entry + 241, 5, []⟩,
   ⟨p.entry + 246, 5, []⟩,
   ⟨p.entry + 251, 5, [(.write, frameBase p - 8,8)]⟩]

theorem periodSendScope (e : Loaded load a) :
    Scoped os.profile a.b (periodSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 230) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 233) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 236) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 32,8) from .inr (frameStore e 32 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 241) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 246) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 251) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b - 8,8) from .inr (callWord e).write))) ?_
  exact Scoped.empty

theorem periodSend (e : Loaded load a) (z : PeriodEnv a)
    (c : Ready a s 230) (value : s.regs.rbp = x) :
    ∃ t, Runs a (periodSendLog a.b) s t ∧ ToPeriod a x s t := by
  have lo := e.geometry.work
  have bank : Saved a (bytes s.mem) := c.bank
  have p := c.here
  let u60 := op4889df s
  have r59 := site59 e p
  have p60 : At a u60 233 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u61 := op4889ee u60
  have r60 := site60 e p60
  have p61 : At a u61 236 := by
    refine ⟨?_,p60.live,p60.frame⟩
    change u60.rip + 3 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  have addr : s.regs.rsp + 32 = a.b.work os.profile := by rw [c.sp,workAddr]
  let u62 := op4889742420 u61
  have r61 := site61 e p61
  have writtenInput : u62.mem = s.mem.writeSize .q (a.b.work os.profile) x := by
    change s.mem.writeSize .q (s.regs.rsp + 32) (s.regs.rbp) = _
    rw [addr,value]
  obtain ⟨fr,bytes0⟩ := store_at e p.frame (.inr lo.write) writtenInput
  have p62 : At a u62 241 := by
    refine ⟨?_,p.live,fr⟩
    change u61.rip + 5 = _
    rw [p61.pc,BitVec.add_assoc];rfl
  have bank0 := bank.store e (localWork e) x
  have view0 := c.view.stack e.geometry lo.read x
  let u63 := op488d742420 u62
  have r62 := site62 e p62
  have p63 : At a u63 246 := by
    refine ⟨?_,p62.live,p62.frame⟩
    change u62.rip + 5 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  let u64 := op488d542428 u63
  have r63 := site63 e p63
  have p64 : At a u64 251 := by
    refine ⟨?_,p63.live,p63.frame⟩
    change u63.rip + 5 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  let t := ope8b0e8ffff u64
  have target : u64.rip+5+(-5968) = a.b.child .period := by
    rw [p64.pc];exact target5 e
  have r64 := site64 e p64 (by
    rw [target]
    exact (z.executable _ (show (periodCode a.b).Contains (a.b.child .period) by
      simp [periodCode,Region.Contains,PTOPeriodUncapped.X86_64.byteImage])).2)
  have link : u64.rip+5 = a.b.resume os.profile 5 := by
    rw [p64.pc,resume5,BitVec.add_assoc];rfl
  have cell := callWord e
  have stk : u64.regs.rsp = frameBase a.b := c.sp
  have ptr : t.regs.rsp = frameBase a.b-8 := by change u64.regs.rsp-8 = _;rw [stk]
  have outMem : t.mem = u64.mem.writeSize .q (frameBase a.b-8) (a.b.resume os.profile 5) := by
    change u64.mem.writeSize .q (u64.regs.rsp-8) (u64.rip+5) = _
    rw [stk,link]
  obtain ⟨fr1,bytes1⟩ := store_at e p64.frame (.inr cell.write) outMem
  change bytes t.mem = written (bytes u62.mem) _ _ at bytes1
  rw [bytes0] at bytes1
  have index : t.mem.readSize .q (a.b.work os.profile) = x := by
    rw [read_word _ _ lo.fit,bytes1,wordPreserved _ _ _ _ ?_,wordWritten]
    left
    have low := callLocal e
    unfold Local at low
    rw [e.geometry.work_nat,← frame_eq _ os]
    have below : (frameBase a.b - 8).toNat + 8 ≤ (frameBase a.b).toNat := by
      have g := e.geometry
      have fit := g.below
      rw [frame_eq _ os]
      have rel := g.fp_nat
      have len : Registered.frame os.profile = 120 := by cases os <;> rfl
      have borrow : 8 ≤ borrowed os.profile := by cases os <;> decide +kernel
      unfold writable at fit
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 8 ≤ _;omega)]
      change _ - 8 + 8 ≤ _
      omega
    omega
  have bank1 := bank0.store e (callLocal e) (a.b.resume os.profile 5)
  have view1 := view0.stack e.geometry cell.read (a.b.resume os.profile 5)
  rw [←bytes1] at bank1 view1
  have run := r59.append (r60.append (r61.append (r62.append (r63.append (r64)))))
  have stack : u61.regs.rsp = frameBase a.b := c.sp
  simp only [observe,p.pc,p60.pc,p61.pc,p62.pc,p63.pc,p64.pc,Ea.addr,Ea.offset,
    Regs.get,Size.bytes,stack,stk,List.cons_append,List.nil_append,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
  refine ⟨t,run,⟨⟨fr1,target,?_,?_,p.live,?_,c.conn,?_,?_,index⟩,
    ⟨bank1,view1,c.state,c.conn,c.ambient⟩,⟨rfl,rfl,rfl,rfl⟩,?_⟩⟩
  · rw [ptr,read_word _ _ cell.fit,bytes1,wordWritten]
  · rw [ptr,Buffers.childSP,frame_eq _ os,show os.profile.stack = 8 by cases os <;> rfl];rfl
  · exact (congrArg Prod.fst c.ambient).trans e.direction
  · change s.regs.rsp + 32 = _
    exact addr
  · change s.regs.rsp + 40 = _
    rw [c.sp,nextAddr]
  · rw [bytes1,wordPreserved _ _ _ _ (.inl (callBelow e))]
    apply wordPreserved
    rw [e.geometry.work_nat,← frame_eq _ os,show workOffset os.profile = 32 by cases os <;> rfl]
    omega

end Quic.OnLossTimer.X86_64
