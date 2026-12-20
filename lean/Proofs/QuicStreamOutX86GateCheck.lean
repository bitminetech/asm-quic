import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86GateCheckSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)


variable {n : Nat} {gate : MayElicit.Input}

def permits (gate : MayElicit.Input) := MayElicit.allowed {gate with needsReference := 1}

def checkResetLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+184,5,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+189,3,[]⟩,
   ⟨b.entry+192,6,[]⟩]

theorem checkResetScope (e : Loaded l a) : Scoped os.profile a.b (checkResetLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 184)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 189)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 192)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkReset (e : Loaded l a) (h : Active a s 184 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate) :
    ∃ t, Path engine os.profile a.b (checkResetLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ Active a t (if permits gate then 198 else 404) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.regs.rsp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.readSize .q (s.regs.rsp+56) = decision gate := by
    rw [slot,Quic.TPWrite.X86_64.read_word _ _ valid]
    exact result
  let u := inst184 s
  let v := inst189 u
  have r0 := at_inst184 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+189 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst189 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+192 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst192 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (checkResetLog os.profile a.b) s (inst192 v) := by
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+56,8)]⟩] s u at r0
    rw [h.pc,slot] at r0
    simpa [checkResetLog,observe,p1,p2] using r0.append (r1.append r2)
  have flag : Cc.e.eval v.flags = !permits gate := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    have rax : u.regs.rax = decision gate := data
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rw [rax,decision_eq,← show permits gate = MayElicit.allowed {gate with needsReference := 1} from rfl]
    cases permits gate <;> simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  rw [inst192,flag] at path
  cases allow : permits gate
  · have target : v.rip+6+206 = a.b.entry+404 := by rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+404) = true :=
      (e.executable _ (g.site (d := 404) (by rw [size os];decide))).2
    simp only [allow,Bool.not_false,if_true] at path
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : v.rip+6 = a.b.entry+198 := by rw [p2,BitVec.add_assoc];rfl
    simp only [allow,Bool.not_true,Bool.false_eq_true,if_false,target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def checkStopLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+470,5,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+475,3,[]⟩,
   ⟨b.entry+478,6,[]⟩]

theorem checkStopScope (e : Loaded l a) : Scoped os.profile a.b (checkStopLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 470)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 475)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 478)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkStop (e : Loaded l a) (h : Active a s 470 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate) :
    ∃ t, Path engine os.profile a.b (checkStopLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ Active a t (if permits gate then 484 else 640) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.regs.rsp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.readSize .q (s.regs.rsp+56) = decision gate := by
    rw [slot,Quic.TPWrite.X86_64.read_word _ _ valid]
    exact result
  let u := inst470 s
  let v := inst475 u
  have r0 := at_inst470 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+475 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst475 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+478 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst478 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (checkStopLog os.profile a.b) s (inst478 v) := by
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+56,8)]⟩] s u at r0
    rw [h.pc,slot] at r0
    simpa [checkStopLog,observe,p1,p2] using r0.append (r1.append r2)
  have flag : Cc.e.eval v.flags = !permits gate := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    have rax : u.regs.rax = decision gate := data
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rw [rax,decision_eq,← show permits gate = MayElicit.allowed {gate with needsReference := 1} from rfl]
    cases permits gate <;> simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  rw [inst478,flag] at path
  cases allow : permits gate
  · have target : v.rip+6+156 = a.b.entry+640 := by rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+640) = true :=
      (e.executable _ (g.site (d := 640) (by rw [size os];decide))).2
    simp only [allow,Bool.not_false,if_true] at path
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : v.rip+6 = a.b.entry+484 := by rw [p2,BitVec.add_assoc];rfl
    simp only [allow,Bool.not_true,Bool.false_eq_true,if_false,target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def checkCreditLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+720,5,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+725,3,[]⟩,
   ⟨b.entry+728,6,[]⟩]

theorem checkCreditScope (e : Loaded l a) : Scoped os.profile a.b (checkCreditLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 720)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 725)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 728)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkCredit (e : Loaded l a) (h : Active a s 720 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate) :
    ∃ t, Path engine os.profile a.b (checkCreditLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ Active a t (if permits gate then 734 else 893) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.regs.rsp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.readSize .q (s.regs.rsp+56) = decision gate := by
    rw [slot,Quic.TPWrite.X86_64.read_word _ _ valid]
    exact result
  let u := inst720 s
  let v := inst725 u
  have r0 := at_inst720 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+725 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst725 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+728 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst728 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (checkCreditLog os.profile a.b) s (inst728 v) := by
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+56,8)]⟩] s u at r0
    rw [h.pc,slot] at r0
    simpa [checkCreditLog,observe,p1,p2] using r0.append (r1.append r2)
  have flag : Cc.e.eval v.flags = !permits gate := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    have rax : u.regs.rax = decision gate := data
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rw [rax,decision_eq,← show permits gate = MayElicit.allowed {gate with needsReference := 1} from rfl]
    cases permits gate <;> simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  rw [inst728,flag] at path
  cases allow : permits gate
  · have target : v.rip+6+159 = a.b.entry+893 := by rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+893) = true :=
      (e.executable _ (g.site (d := 893) (by rw [size os];decide))).2
    simp only [allow,Bool.not_false,if_true] at path
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : v.rip+6 = a.b.entry+734 := by rw [p2,BitVec.add_assoc];rfl
    simp only [allow,Bool.not_true,Bool.false_eq_true,if_false,target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def resultLog (p : Profile) (b : Buffers) : Control → List Event
  | .reset => checkResetLog p b
  | .stop => checkStopLog p b
  | .credit => checkCreditLog p b

def emitAt : Control → Nat
  | .reset => 198
  | .stop => 484
  | .credit => 734

theorem checkGate (e : Loaded l a) (ctx : GateContext) (h : AfterGate a s ctx) :
    ∃ t, Path engine os.profile a.b (resultLog os.profile a.b ctx.c) s t ∧
      t.mem = s.mem ∧ Active a t
        (if permits ctx.gate then emitAt ctx.c else guardExit ctx.c .skip) ctx.n := by
  obtain ⟨c,gate,m,n⟩ := ctx
  cases c
  · exact checkReset e h.active h.result
  · exact checkStop e h.active h.result
  · exact checkCredit e h.active h.result

theorem resultScope (e : Loaded l a) (c : Control) :
    Scoped os.profile a.b (resultLog os.profile a.b c) := by
  cases c
  · exact checkResetScope e
  · exact checkStopScope e
  · exact checkCreditScope e

end Quic.StreamOut.X86_64
