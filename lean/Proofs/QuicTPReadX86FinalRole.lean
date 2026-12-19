import Proofs.QuicTPReadX86FinalChecks

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))


open Quic.HeapAlloc (readLE)
def endRoleOp0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags,rip := s.rip+5}

theorem endRoleOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1328) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0),5⟩] s (endRoleOp0 s) := by
  apply wrapperAt e.geometry (size os _) 1328 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar endRoleOp0
  all_goals try rfl

def endRoleOp1 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+30) else {s with rip := s.rip+2}

theorem endRoleOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1333) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 30,2⟩] s (endRoleOp1 s) := by
  apply wrapperAt e.geometry (size os _) 1333 ⟨.jcc .ne 30,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar endRoleOp1
  all_goals try rfl

def finalRoleLog (b : Buffers) : List Event :=
  [⟨b.entry+1328,5,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+1333,2,[]⟩]

theorem finalRoleScope (e : Loaded l a) : Scoped os.profile a.b (finalRoleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1328)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads os.profile a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1333)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem finalRoleCheck (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1328 cur [] q) :
    ∃ t, Route engine os.profile a.b c ((finalRoleLog a.b).map Observation.step) s t ∧
      LoopAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).server = false then 1335 else 1365) cur [] q := by
  have p0 := h.pc
  have r0 := endRoleOpStep0 e h.frame h.live h.pc
  let u := endRoleOp0 s
  have pc : u.rip = a.b.entry + 1333 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := endRoleOpStep1 (s := u) e (h.frame.sameMem rfl) h.live pc
  have path : Path engine os.profile a.b (finalRoleLog a.b) s (endRoleOp1 u) := by
    have steps := r0.append r1
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,pc,h.conn,finalRoleLog] using steps
  have run := Route.block (c := c) path (finalRoleScope e)
  have flag : Cc.ne.eval u.flags = decide (¬ ((context (view (bytes a.initial.mem) a.b.connection)).server = false)) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags) = _
    rw [different,h.conn]
    rw [read_word _ _ (show (a.b.connection+16).toNat+8 ≤ 2^64 from e.geometry.connectionFit (d := 16) (by decide)),h.mem.roleWord e.geometry e.valid]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,roleZero]
  unfold endRoleOp1 at run
  rw [flag] at run
  by_cases ok : (context (view (bytes a.initial.mem) a.b.connection)).server = false
  · have good : ¬ ¬ ((context (view (bytes a.initial.mem) a.b.connection)).server = false) := fun bad => bad ok
    simp only [decide_eq_true_eq,if_neg good,if_pos ok] at run ⊢
    have target : u.rip + 2 = a.b.entry + 1335 := by
      rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩⟩
  · simp only [decide_eq_true_eq,if_pos ok,if_neg ok] at run ⊢
    have target : u.rip + 2 + 30 = a.b.entry + 1365 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1365) = true :=
      (e.executable _ (e.geometry.site (d := 1365) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩⟩



def endRetryOp0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 2048) s.undefBit.1 s.flags, rip := s.rip+8}

theorem endRetryOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1345) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 2048),8⟩] s (endRetryOp0 s) := by
  apply wrapperAt e.geometry (size os _) 1345 ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 2048),8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar endRetryOp0
  all_goals try rfl

def endRetryOp1 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+10) else {s with rip := s.rip+2}

theorem endRetryOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1353) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 10,2⟩] s (endRetryOp1 s) := by
  apply wrapperAt e.geometry (size os _) 1353 ⟨.jcc .e 10,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar endRetryOp1
  all_goals try rfl

def finalRetryLog (b : Buffers) : List Event :=
  [⟨b.entry+1345,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+1353,2,[]⟩]

theorem finalRetryScope (e : Loaded l a) : Scoped os.profile a.b (finalRetryLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1345)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8))
      (show reads os.profile a.b (a.b.connection+72) 8 from
        .inl (g.connectionRead (d := 72) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1353)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem finalRetryCheck (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 1345 cur [] q) :
    ∃ t, Route engine os.profile a.b c ((finalRetryLog a.b).map Observation.step) s t ∧
      LoopAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).retried = false then 1365 else 1355) cur [] q := by
  have p0 := h.pc
  have r0 := endRetryOpStep0 e h.frame h.live h.pc
  let u := endRetryOp0 s
  have pc : u.rip = a.b.entry + 1353 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := endRetryOpStep1 (s := u) e (h.frame.sameMem rfl) h.live pc
  have path : Path engine os.profile a.b (finalRetryLog a.b) s (endRetryOp1 u) := by
    have steps := r0.append r1
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,pc,h.conn,finalRetryLog] using steps
  have flag : Cc.e.eval u.flags = decide ((context (view (bytes a.initial.mem) a.b.connection)).retried = false) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 2048) s.undefBit.1 s.flags) = _
    rw [h.conn,read_word _ _ (show (a.b.connection+72).toNat+8 ≤ 2^64 from
      e.geometry.connectionFit (d := 72) (by decide)),show wordAt (bytes s.mem) (a.b.connection+72) = BitVec.ofNat 64 (readLE (view (bytes a.initial.mem) a.b.connection) 72 8) from h.mem.connectionWord e.geometry (d := 72) (by decide)]
    apply Bool.eq_iff_iff.mpr
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
    exact retryClear _
  have run := Route.block (c := c) path (finalRetryScope e)
  unfold endRetryOp1 at run
  rw [flag] at run
  by_cases reject : (context (view (bytes a.initial.mem) a.b.connection)).retried = false
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u.rip + 2 + 10 = a.b.entry + 1365 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1365) = true :=
      (e.executable _ (e.geometry.site (d := 1365) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u.rip + 2 = a.b.entry + 1355 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩⟩


end Quic.TPRead.X86_64
