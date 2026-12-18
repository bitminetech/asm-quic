import Proofs.QuicOnStopSendingX86Put
import Proofs.QuicOnStopSendingBridge


namespace Quic.OnStopSending.X86_64

open X86
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem drop_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 81 + 5 + (-2550) = (buffers a).dropEntry := by
  have h := call_target e e.link.drop (-2464) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.drop.symm

theorem drop_canonical (e : Loaded load a) : canonical a.b.dropEntry = true := by
  exact (e.executable _ ⟨body os.profile a.b .drop,
    List.getElem_mem _, body_entry os.profile a.b .drop⟩).2

theorem otherWord {r region : Region} {v x : Address} (ok : inside region v 8)
    (apart : region.Disjoint r) (slot : inside r x 8) (mem : Bytes) (w : Address) :
    wordAt (written mem v w) x = wordAt mem x := by
  apply wordPreserved
  by_cases lower : v.toNat ≤ x.toNat
  · left
    apply Nat.le_of_not_lt
    intro overlap
    exact apart x (submem ok (x := x) ⟨lower,overlap⟩)
      (submem slot (x := x) ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < 8; decide)⟩)
  · right
    apply Nat.le_of_not_lt
    intro overlap
    exact apart v (submem ok (x := v) ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < 8; decide)⟩)
      (submem slot (x := v) ⟨by change x.toNat ≤ v.toNat; omega,overlap⟩)

structure Dropping (a : Invocation os) (s : Cpu) : Prop where
  frame : Framed a s
  after : After a (bytes s.mem)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  r13 : s.regs.r13 = a.initial.regs.r13
  r14 : s.regs.r14 = a.initial.regs.r14
  r15 : s.regs.r15 = a.initial.regs.r15
  sp : s.regs.rsp = a.b.childSP os.profile
  state : s.regs.rbx = a.b.state
  output : s.regs.rbp = a.b.output
  errorCode : s.regs.r12 = BitVec.ofNat 64 a.input.errorCode.val
  pc : s.rip = a.b.dropEntry
  link : s.mem.readSize .q s.regs.rsp = (a.b.dropResume os.profile)
  arg : s.regs.rdi = a.b.state
  req : s.regs.rsi = (a.b.output + 8)

def dropLog (p : Buffers) : List Event :=
  [⟨p.entry + 74, 3, []⟩,
   ⟨p.entry + 77, 4, []⟩,
   ⟨p.entry + 81, 5, [(.write,frameBase p - 8,8)]⟩]

theorem issueDrop (e : Loaded load a) (h : After a (bytes s.mem)) (k : Marked a s 74) :
    ∃ t, Runs a (dropLog (buffers a)) s t ∧ Dropping a t := by
  have c := k.base
  have pc := k.pc
  have p21 := c.atPC (off := 74) pc
  let u22 := op4889df s
  have r21 := site21 e p21
  have p22 : At a u22 77 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  let u23 := op488d7508 u22
  have r22 := site22 e p22
  have p23 : At a u23 81 := by
    refine ⟨?_,c.live,c.frame⟩
    change u22.rip + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  have r23 := site23 e p23 (by rw [p23.pc,drop_target e]; exact drop_canonical e)
  let t := ope80af6ffff u23
  have target : t.rip = a.b.dropEntry := by
    unfold t ope80af6ffff; dsimp only
    rw [p23.pc]; exact drop_target e
  have resume : u23.rip + 5 = a.b.dropResume os.profile := by
    rw [p23.pc,BitVec.add_assoc]
    cases os <;> rfl
  have run := ((r21.append r22).append r23)
  have ctl : Control a (bytes s.mem) u23 := ⟨c.sp,c.frame,fun _ _ => rfl,c.spill⟩
  obtain ⟨frame,same,spill,link,mem⟩ := nested_return e ctl (t := t) (a.b.dropResume os.profile)
    (by rw [← resume]; rfl)
  have sp : u23.regs.rsp = frameBase (buffers a) := c.sp
  refine ⟨t,?_,frame,?_,spill,c.live,c.ambient,c.r13,c.r14,c.r15,
    (congrArg (· - 8) sp).trans (child_stack a),k.state,k.output,k.errorCode,target,?_,k.state,?_⟩
  · simp only [observe,List.cons_append,List.nil_append,p21.pc,p22.pc,p23.pc,sp] at run
    exact run
  · have g := e.geometry
    have cell := (nested_cell e).1.read
    have dis := g.answerApart List.mem_cons_self
    refine ⟨(same.agree g).trans h.arena,?_,?_⟩
    · rw [mem]
      exact (otherWord cell (fun x hx hy => dis x hy hx) g.answerWords.1 _ _).trans h.code
    · rw [mem]
      exact (otherWord cell (fun x hx hy => dis x hy hx) g.answerWords.2.1 _ _).trans h.offset
  · change t.mem.readSize .q (u23.regs.rsp-8) = _
    rw [sp]; exact link
  · change s.regs.rbp+8 = _
    rw [k.output]

end Quic.OnStopSending.X86_64
