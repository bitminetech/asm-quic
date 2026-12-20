import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86GateCheckSites

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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

def permits (gate : MayElicit.Input) (c : Control) := MayElicit.allowed {gate with needsReference := c.need}

def checkDoneLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+119,5,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+124,3,[]⟩,
   ⟨b.entry+127,2,[]⟩]

theorem checkDoneScope (e : Loaded l a) : Scoped os.profile a.b (checkDoneLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 119)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 127)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkDone (e : Loaded l a) (h : Active a s 119 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate .done) :
    ∃ t, Path engine os.profile a.b (checkDoneLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ Active a t (if permits gate .done then 129 else 182) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.regs.rsp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.readSize .q (s.regs.rsp+56) = decision gate .done := by
    rw [slot,Quic.TPWrite.X86_64.read_word _ _ valid]
    exact result
  let u := inst119 s
  let v := inst124 u
  have r0 := at_inst119 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+124 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst124 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+127 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst127 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (checkDoneLog os.profile a.b) s (inst127 v) := by
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+56,8)]⟩] s u at r0
    rw [h.pc,slot] at r0
    simpa [checkDoneLog,observe,p1,p2] using r0.append (r1.append r2)
  have flag : Cc.e.eval v.flags = !permits gate .done := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    have rax : u.regs.rax = decision gate .done := data
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rw [rax,decision_eq,← show permits gate .done = MayElicit.allowed {gate with needsReference := Control.need .done} from rfl]
    cases permits gate .done <;> simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  rw [inst127,flag] at path
  cases allow : permits gate .done
  · have target : v.rip+2+53 = a.b.entry+182 := by rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+182) = true :=
      (e.executable _ (g.site (d := 182) (by rw [size os];decide))).2
    simp only [allow,Bool.not_false,if_true] at path
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : v.rip+2 = a.b.entry+129 := by rw [p2,BitVec.add_assoc];rfl
    simp only [allow,Bool.not_true,Bool.false_eq_true,if_false,target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def checkResponseLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+240,5,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+245,3,[]⟩,
   ⟨b.entry+248,2,[]⟩]

theorem checkResponseScope (e : Loaded l a) : Scoped os.profile a.b (checkResponseLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 240)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 245)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkResponse (e : Loaded l a) (h : Active a s 240 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate .response) :
    ∃ t, Path engine os.profile a.b (checkResponseLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ Active a t (if permits gate .response then 250 else 288) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.regs.rsp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.readSize .q (s.regs.rsp+56) = decision gate .response := by
    rw [slot,Quic.TPWrite.X86_64.read_word _ _ valid]
    exact result
  let u := inst240 s
  let v := inst245 u
  have r0 := at_inst240 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+245 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst245 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+248 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst248 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (checkResponseLog os.profile a.b) s (inst248 v) := by
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+56,8)]⟩] s u at r0
    rw [h.pc,slot] at r0
    simpa [checkResponseLog,observe,p1,p2] using r0.append (r1.append r2)
  have flag : Cc.e.eval v.flags = !permits gate .response := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    have rax : u.regs.rax = decision gate .response := data
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rw [rax,decision_eq,← show permits gate .response = MayElicit.allowed {gate with needsReference := Control.need .response} from rfl]
    cases permits gate .response <;> simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  rw [inst248,flag] at path
  cases allow : permits gate .response
  · have target : v.rip+2+38 = a.b.entry+288 := by rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+288) = true :=
      (e.executable _ (g.site (d := 288) (by rw [size os];decide))).2
    simp only [allow,Bool.not_false,if_true] at path
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : v.rip+2 = a.b.entry+250 := by rw [p2,BitVec.add_assoc];rfl
    simp only [allow,Bool.not_true,Bool.false_eq_true,if_false,target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def checkRetireLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+362,5,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+367,3,[]⟩,
   ⟨b.entry+370,2,[]⟩]

theorem checkRetireScope (e : Loaded l a) : Scoped os.profile a.b (checkRetireLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 362)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 367)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 370)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkRetire (e : Loaded l a) (h : Active a s 362 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate .retire) :
    ∃ t, Path engine os.profile a.b (checkRetireLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ Active a t (if permits gate .retire then 372 else 485) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.regs.rsp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.readSize .q (s.regs.rsp+56) = decision gate .retire := by
    rw [slot,Quic.TPWrite.X86_64.read_word _ _ valid]
    exact result
  let u := inst362 s
  let v := inst367 u
  have r0 := at_inst362 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+367 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst367 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+370 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst370 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (checkRetireLog os.profile a.b) s (inst370 v) := by
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+56,8)]⟩] s u at r0
    rw [h.pc,slot] at r0
    simpa [checkRetireLog,observe,p1,p2] using r0.append (r1.append r2)
  have flag : Cc.e.eval v.flags = !permits gate .retire := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    have rax : u.regs.rax = decision gate .retire := data
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rw [rax,decision_eq,← show permits gate .retire = MayElicit.allowed {gate with needsReference := Control.need .retire} from rfl]
    cases permits gate .retire <;> simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  rw [inst370,flag] at path
  cases allow : permits gate .retire
  · have target : v.rip+2+113 = a.b.entry+485 := by rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+485) = true :=
      (e.executable _ (g.site (d := 485) (by rw [size os];decide))).2
    simp only [allow,Bool.not_false,if_true] at path
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : v.rip+2 = a.b.entry+372 := by rw [p2,BitVec.add_assoc];rfl
    simp only [allow,Bool.not_true,Bool.false_eq_true,if_false,target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def checkDataLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+551,5,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+556,3,[]⟩,
   ⟨b.entry+559,2,[]⟩]

theorem checkDataScope (e : Loaded l a) : Scoped os.profile a.b (checkDataLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 551)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 556)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 559)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkData (e : Loaded l a) (h : Active a s 551 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate .data) :
    ∃ t, Path engine os.profile a.b (checkDataLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ Active a t (if permits gate .data then 561 else 670) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.regs.rsp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.readSize .q (s.regs.rsp+56) = decision gate .data := by
    rw [slot,Quic.TPWrite.X86_64.read_word _ _ valid]
    exact result
  let u := inst551 s
  let v := inst556 u
  have r0 := at_inst551 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+556 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst556 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+559 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst559 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (checkDataLog os.profile a.b) s (inst559 v) := by
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+56,8)]⟩] s u at r0
    rw [h.pc,slot] at r0
    simpa [checkDataLog,observe,p1,p2] using r0.append (r1.append r2)
  have flag : Cc.e.eval v.flags = !permits gate .data := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    have rax : u.regs.rax = decision gate .data := data
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rw [rax,decision_eq,← show permits gate .data = MayElicit.allowed {gate with needsReference := Control.need .data} from rfl]
    cases permits gate .data <;> simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  rw [inst559,flag] at path
  cases allow : permits gate .data
  · have target : v.rip+2+109 = a.b.entry+670 := by rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+670) = true :=
      (e.executable _ (g.site (d := 670) (by rw [size os];decide))).2
    simp only [allow,Bool.not_false,if_true] at path
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : v.rip+2 = a.b.entry+561 := by rw [p2,BitVec.add_assoc];rfl
    simp only [allow,Bool.not_true,Bool.false_eq_true,if_false,target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def checkStreamsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+736,5,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+741,3,[]⟩,
   ⟨b.entry+744,2,[]⟩]

theorem checkStreamsScope (e : Loaded l a) : Scoped os.profile a.b (checkStreamsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 736)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 741)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 744)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkStreams (e : Loaded l a) (h : Active a s 736 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate .streams) :
    ∃ t, Path engine os.profile a.b (checkStreamsLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ Active a t (if permits gate .streams then 746 else 855) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.regs.rsp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.readSize .q (s.regs.rsp+56) = decision gate .streams := by
    rw [slot,Quic.TPWrite.X86_64.read_word _ _ valid]
    exact result
  let u := inst736 s
  let v := inst741 u
  have r0 := at_inst736 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+741 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst741 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+744 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst744 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (checkStreamsLog os.profile a.b) s (inst744 v) := by
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+56,8)]⟩] s u at r0
    rw [h.pc,slot] at r0
    simpa [checkStreamsLog,observe,p1,p2] using r0.append (r1.append r2)
  have flag : Cc.e.eval v.flags = !permits gate .streams := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    have rax : u.regs.rax = decision gate .streams := data
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rw [rax,decision_eq,← show permits gate .streams = MayElicit.allowed {gate with needsReference := Control.need .streams} from rfl]
    cases permits gate .streams <;> simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  rw [inst744,flag] at path
  cases allow : permits gate .streams
  · have target : v.rip+2+109 = a.b.entry+855 := by rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+855) = true :=
      (e.executable _ (g.site (d := 855) (by rw [size os];decide))).2
    simp only [allow,Bool.not_false,if_true] at path
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : v.rip+2 = a.b.entry+746 := by rw [p2,BitVec.add_assoc];rfl
    simp only [allow,Bool.not_true,Bool.false_eq_true,if_false,target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def resultLog (p : Profile) (b : Buffers) : Control → List Event
  | .done => checkDoneLog p b
  | .response => checkResponseLog p b
  | .retire => checkRetireLog p b
  | .data => checkDataLog p b
  | .streams => checkStreamsLog p b

def emitAt : Control → Nat
  | .done => 129
  | .response => 250
  | .retire => 372
  | .data => 561
  | .streams => 746

def controlEnd : Control → Nat
  | .done => 182
  | .response => 288
  | .retire => 485
  | .data => 670
  | .streams => 855

theorem checkGate (e : Loaded l a) (ctx : GateContext) (h : AfterGate a s ctx) :
    ∃ t, Path engine os.profile a.b (resultLog os.profile a.b ctx.c) s t ∧
      t.mem = s.mem ∧ Active a t
        (if permits ctx.gate ctx.c then emitAt ctx.c else controlEnd ctx.c) ctx.n := by
  obtain ⟨c,gate,m,n⟩ := ctx
  cases c
  · exact checkDone e h.active h.result
  · exact checkResponse e h.active h.result
  · exact checkRetire e h.active h.result
  · exact checkData e h.active h.result
  · exact checkStreams e h.active h.result

theorem resultScope (e : Loaded l a) (c : Control) :
    Scoped os.profile a.b (resultLog os.profile a.b c) := by
  cases c
  · exact checkDoneScope e
  · exact checkResponseScope e
  · exact checkRetireScope e
  · exact checkDataScope e
  · exact checkStreamsScope e

end Quic.AppFrames.X86_64
