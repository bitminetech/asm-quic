import Proofs.QuicTPReadX86Fields

namespace Quic.TPRead.X86_64

open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}

open Quic.StreamFree.Registered (subinside subvalid wordAt)

def odcidTest (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q s.regs.rsp &&& 1) s.undefBit.1 s.flags, rip := s.rip+8}

def odcidBranch (s : Cpu) : Cpu :=
  {s with rip := if Cc.e.eval s.flags then s.rip+2+96 else s.rip+2}

theorem odcidPath (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1335) (sp : s.regs.rsp = a.b.fp os.profile) :
    Path engine os.profile a.b [⟨a.b.entry+1335,8,[(.read,a.b.fp os.profile,8)]⟩] s (odcidTest s) := by
  have r : Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 1), 8⟩] s (odcidTest s) := by
    apply wrapperAt e.geometry (size os _) 1335 ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 1), 8⟩
      (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
    evaluateScalar odcidTest
    all_goals try rfl
  simpa [observe,pc,sp,Ea.addr,Ea.offset,Regs.get,Size.bytes] using r

theorem odcidBranchPath (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1343) :
    Path engine os.profile a.b [⟨a.b.entry+1343,2,[]⟩] s (odcidBranch s) := by
  have r : Path engine os.profile a.b [observe s ⟨.jcc .e 96, 2⟩] s (odcidBranch s) := by
    apply wrapperAt e.geometry (size os _) 1343 ⟨.jcc .e 96, 2⟩
      (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
    have canon : canonical (a.b.entry+1343#64+2#64+96#64) = true := by
      simp only [BitVec.add_assoc]
      exact (e.executable _ (e.geometry.site (d := 1441) (by rw [size os]; decide))).2
    evaluateScalar odcidBranch
    all_goals split <;> first | rfl | exact if_pos canon
  simpa [observe,pc] using r

def odcidLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1335,8,[(.read,b.fp p,8)]⟩,⟨b.entry+1343,2,[]⟩]

theorem odcidGuard {cur : Address} {q : Pending} (e : Loaded l a)
    (h : LoopAt a s 1335 cur [] q) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c ((odcidLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if 0 ∈ q.seen then 1345 else 1441) cur [] q := by
  let u := odcidTest s
  have pc : u.rip = a.b.entry + 1343 := by
    change s.rip + 8 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p := (odcidPath e h.frame h.live h.pc h.sp).append
    (odcidBranchPath (s := u) e (h.frame.sameMem rfl) h.live pc)
  have mem : (0,mask q.seen) ∈ limitSlots (stageOffset os.profile) q.limits ++
      (0,mask q.seen)::saved a.initial := List.mem_append_right _ List.mem_cons_self
  have access := (h.mem.words.aligned _ _ mem).1
  have value := h.mem.words.value _ _ mem
  rw [show cell os.profile a.b 0 = a.b.fp os.profile by simp [cell]] at access value
  have scope : Scoped os.profile a.b (odcidLog os.profile a.b) :=
    .cons (e.geometry.observed (d := 1335) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,a.b.fp os.profile,8))
        (show reads os.profile a.b (a.b.fp os.profile) 8 from
          .inr (.inr (subinside (Geometry.scratchStack _ _) access)))))
      (.cons (e.geometry.observed (d := 1343) (by rw [size os];decide) (by decide) noAccess) .empty)
  have cond : Cc.e.eval u.flags = decide (mask q.seen &&& bit 0 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q s.regs.rsp &&& 1) s.undefBit.1 s.flags) = _
    rw [h.sp,Quic.TPWrite.X86_64.read_word s.mem (a.b.fp os.profile) (subvalid e.geometry.scratch access),value]
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q,bit]
    apply Bool.eq_iff_iff.mpr
    simp
  refine ⟨odcidBranch u,.block p scope,h.frame.sameMem rfl,h.live,?_,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩
  change (if Cc.e.eval u.flags then u.rip+2+96 else u.rip+2) = _
  rw [cond,pc]
  by_cases ok : 0 ∈ q.seen <;>
    simp only [decide_eq_true_eq,test_mask _ 0 (by decide),ok,not_true_eq_false,not_false_eq_true,if_true,if_false,BitVec.add_assoc] <;> rfl

def retryIDTest (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q s.regs.rsp &&& 65536) s.undefBit.1 s.flags, rip := s.rip+8}

def retryIDBranch (s : Cpu) : Cpu :=
  {s with rip := if Cc.e.eval s.flags then s.rip+2+76 else s.rip+2}

theorem retryIDPath (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1355) (sp : s.regs.rsp = a.b.fp os.profile) :
    Path engine os.profile a.b [⟨a.b.entry+1355,8,[(.read,a.b.fp os.profile,8)]⟩] s (retryIDTest s) := by
  have r : Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 65536), 8⟩] s (retryIDTest s) := by
    apply wrapperAt e.geometry (size os _) 1355 ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 65536), 8⟩
      (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
    evaluateScalar retryIDTest
    all_goals try rfl
  simpa [observe,pc,sp,Ea.addr,Ea.offset,Regs.get,Size.bytes] using r

theorem retryIDBranchPath (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1363) :
    Path engine os.profile a.b [⟨a.b.entry+1363,2,[]⟩] s (retryIDBranch s) := by
  have r : Path engine os.profile a.b [observe s ⟨.jcc .e 76, 2⟩] s (retryIDBranch s) := by
    apply wrapperAt e.geometry (size os _) 1363 ⟨.jcc .e 76, 2⟩
      (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
    have canon : canonical (a.b.entry+1363#64+2#64+76#64) = true := by
      simp only [BitVec.add_assoc]
      exact (e.executable _ (e.geometry.site (d := 1441) (by rw [size os]; decide))).2
    evaluateScalar retryIDBranch
    all_goals split <;> first | rfl | exact if_pos canon
  simpa [observe,pc] using r

def retryIDLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1355,8,[(.read,b.fp p,8)]⟩,⟨b.entry+1363,2,[]⟩]

theorem retryIDGuard {cur : Address} {q : Pending} (e : Loaded l a)
    (h : LoopAt a s 1355 cur [] q) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c ((retryIDLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if 16 ∈ q.seen then 1365 else 1441) cur [] q := by
  let u := retryIDTest s
  have pc : u.rip = a.b.entry + 1363 := by
    change s.rip + 8 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p := (retryIDPath e h.frame h.live h.pc h.sp).append
    (retryIDBranchPath (s := u) e (h.frame.sameMem rfl) h.live pc)
  have mem : (0,mask q.seen) ∈ limitSlots (stageOffset os.profile) q.limits ++
      (0,mask q.seen)::saved a.initial := List.mem_append_right _ List.mem_cons_self
  have access := (h.mem.words.aligned _ _ mem).1
  have value := h.mem.words.value _ _ mem
  rw [show cell os.profile a.b 0 = a.b.fp os.profile by simp [cell]] at access value
  have scope : Scoped os.profile a.b (retryIDLog os.profile a.b) :=
    .cons (e.geometry.observed (d := 1355) (by rw [size os];decide) (by decide)
      (singleAccess (x := (.read,a.b.fp os.profile,8))
        (show reads os.profile a.b (a.b.fp os.profile) 8 from
          .inr (.inr (subinside (Geometry.scratchStack _ _) access)))))
      (.cons (e.geometry.observed (d := 1363) (by rw [size os];decide) (by decide) noAccess) .empty)
  have cond : Cc.e.eval u.flags = decide (mask q.seen &&& bit 16 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q s.regs.rsp &&& 65536) s.undefBit.1 s.flags) = _
    rw [h.sp,Quic.TPWrite.X86_64.read_word s.mem (a.b.fp os.profile) (subvalid e.geometry.scratch access),value]
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q,bit]
    apply Bool.eq_iff_iff.mpr
    simp
  refine ⟨retryIDBranch u,.block p scope,h.frame.sameMem rfl,h.live,?_,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩
  change (if Cc.e.eval u.flags then u.rip+2+76 else u.rip+2) = _
  rw [cond,pc]
  by_cases ok : 16 ∈ q.seen <;>
    simp only [decide_eq_true_eq,test_mask _ 16 (by decide),ok,not_true_eq_false,not_false_eq_true,if_true,if_false,BitVec.add_assoc] <;> rfl

end Quic.TPRead.X86_64
