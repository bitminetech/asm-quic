import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutARM64GateImage
import Proofs.QuicStreamOutARM64GateCheckSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)


variable {n : Nat} {gate : MayElicit.Input}

def permits (gate : MayElicit.Input) := MayElicit.allowed {gate with needsReference := 1}

def checkResetLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+168,4,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+172,4,[]⟩]

theorem checkResetScope (e : Loaded l a) : Scoped os.profile a.b (checkResetLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 168)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 172)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkReset (e : Loaded l a) (h : Active a s 168 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate) :
    ∃ t, Path engine os.profile a.b (checkResetLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ Active a t (if permits gate then 176 else 376) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.sp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.read64 (s.sp+56) = decision gate := by
    rw [slot,Quic.TPWrite.ARM64.read_word _ _ valid]
    exact result
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst168 s
  have r0 := at_inst168 e h.frame h.live h.pc al (h.frame.read e _ _ (by
    rw [slot];exact .inr (.inr (.inr hit))))
  have p1 : u.pc = a.b.entry+172 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst172 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+168,4,[(.read,s.sp+56,8)]⟩] s u at r0
  rw [slot] at r0
  have path : Path engine os.profile a.b (checkResetLog os.profile a.b) s (inst172 u) :=
    r0.append r1
  have value : reg u 0 = decision gate := data
  rw [inst172,value,decision_eq,← show permits gate = MayElicit.allowed {gate with needsReference := 1} from rfl] at path
  cases allow : permits gate
  · have target : u.pc+204 = a.b.entry+376 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,Bool.false_eq_true,if_false,if_true,target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+176 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,if_true,if_neg (by decide : (1 : Address) ≠ 0),target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def checkStopLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+432,4,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+436,4,[]⟩]

theorem checkStopScope (e : Loaded l a) : Scoped os.profile a.b (checkStopLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkStop (e : Loaded l a) (h : Active a s 432 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate) :
    ∃ t, Path engine os.profile a.b (checkStopLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ Active a t (if permits gate then 440 else 592) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.sp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.read64 (s.sp+56) = decision gate := by
    rw [slot,Quic.TPWrite.ARM64.read_word _ _ valid]
    exact result
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst432 s
  have r0 := at_inst432 e h.frame h.live h.pc al (h.frame.read e _ _ (by
    rw [slot];exact .inr (.inr (.inr hit))))
  have p1 : u.pc = a.b.entry+436 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst436 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+432,4,[(.read,s.sp+56,8)]⟩] s u at r0
  rw [slot] at r0
  have path : Path engine os.profile a.b (checkStopLog os.profile a.b) s (inst436 u) :=
    r0.append r1
  have value : reg u 0 = decision gate := data
  rw [inst436,value,decision_eq,← show permits gate = MayElicit.allowed {gate with needsReference := 1} from rfl] at path
  cases allow : permits gate
  · have target : u.pc+156 = a.b.entry+592 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,Bool.false_eq_true,if_false,if_true,target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+440 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,if_true,if_neg (by decide : (1 : Address) ≠ 0),target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def checkCreditLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+656,4,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+660,4,[]⟩]

theorem checkCreditScope (e : Loaded l a) : Scoped os.profile a.b (checkCreditLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 656)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 660)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkCredit (e : Loaded l a) (h : Active a s 656 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate) :
    ∃ t, Path engine os.profile a.b (checkCreditLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ Active a t (if permits gate then 664 else 816) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.sp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.read64 (s.sp+56) = decision gate := by
    rw [slot,Quic.TPWrite.ARM64.read_word _ _ valid]
    exact result
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst656 s
  have r0 := at_inst656 e h.frame h.live h.pc al (h.frame.read e _ _ (by
    rw [slot];exact .inr (.inr (.inr hit))))
  have p1 : u.pc = a.b.entry+660 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst660 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+656,4,[(.read,s.sp+56,8)]⟩] s u at r0
  rw [slot] at r0
  have path : Path engine os.profile a.b (checkCreditLog os.profile a.b) s (inst660 u) :=
    r0.append r1
  have value : reg u 0 = decision gate := data
  rw [inst660,value,decision_eq,← show permits gate = MayElicit.allowed {gate with needsReference := 1} from rfl] at path
  cases allow : permits gate
  · have target : u.pc+156 = a.b.entry+816 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,Bool.false_eq_true,if_false,if_true,target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+664 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,if_true,if_neg (by decide : (1 : Address) ≠ 0),target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def resultLog (p : Profile) (b : Buffers) : Control → List Event
  | .reset => checkResetLog p b
  | .stop => checkStopLog p b
  | .credit => checkCreditLog p b

def emitAt : Control → Nat
  | .reset => 176
  | .stop => 440
  | .credit => 664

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

end Quic.StreamOut.ARM64
