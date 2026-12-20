import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64GateCheckSites

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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

def permits (gate : MayElicit.Input) (c : Control) := MayElicit.allowed {gate with needsReference := c.need}

def checkDoneLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+132,4,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+136,4,[]⟩]

theorem checkDoneScope (e : Loaded l a) : Scoped os.profile a.b (checkDoneLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 132)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 136)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkDone (e : Loaded l a) (h : Active a s 132 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate .done) :
    ∃ t, Path engine os.profile a.b (checkDoneLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ (Control.done = .retire → reg t 24 = a.b.q.sequence.toBitVec) ∧ Active a t (if permits gate .done then 140 else 188) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.sp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.read64 (s.sp+56) = decision gate .done := by
    rw [slot,Quic.TPWrite.ARM64.read_word _ _ valid]
    exact result
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst132 s
  have r0 := at_inst132 e h.frame h.live h.pc al (h.frame.read e _ _ (by
    rw [slot];exact .inr (.inr (.inr hit))))
  have p1 : u.pc = a.b.entry+136 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst136 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+132,4,[(.read,s.sp+56,8)]⟩] s u at r0
  rw [slot] at r0
  have path : Path engine os.profile a.b (checkDoneLog os.profile a.b) s (inst136 u) :=
    r0.append r1
  have value : reg u 0 = decision gate .done := data
  rw [inst136,value,decision_eq,← show permits gate .done = MayElicit.allowed {gate with needsReference := Control.need .done} from rfl] at path
  cases allow : permits gate .done
  · have target : u.pc+52 = a.b.entry+188 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,Bool.false_eq_true,if_false,if_true,target] at path
    exact ⟨_,path,rfl,(fun eq => nomatch eq),⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+140 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,if_true,if_neg (by decide : (1 : Address) ≠ 0),target] at path
    exact ⟨_,path,rfl,(fun eq => nomatch eq),⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def checkResponseLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+244,4,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+248,4,[]⟩]

theorem checkResponseScope (e : Loaded l a) : Scoped os.profile a.b (checkResponseLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 244)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkResponse (e : Loaded l a) (h : Active a s 244 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate .response) :
    ∃ t, Path engine os.profile a.b (checkResponseLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ (Control.response = .retire → reg t 24 = a.b.q.sequence.toBitVec) ∧ Active a t (if permits gate .response then 252 else 288) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.sp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.read64 (s.sp+56) = decision gate .response := by
    rw [slot,Quic.TPWrite.ARM64.read_word _ _ valid]
    exact result
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst244 s
  have r0 := at_inst244 e h.frame h.live h.pc al (h.frame.read e _ _ (by
    rw [slot];exact .inr (.inr (.inr hit))))
  have p1 : u.pc = a.b.entry+248 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst248 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+244,4,[(.read,s.sp+56,8)]⟩] s u at r0
  rw [slot] at r0
  have path : Path engine os.profile a.b (checkResponseLog os.profile a.b) s (inst248 u) :=
    r0.append r1
  have value : reg u 0 = decision gate .response := data
  rw [inst248,value,decision_eq,← show permits gate .response = MayElicit.allowed {gate with needsReference := Control.need .response} from rfl] at path
  cases allow : permits gate .response
  · have target : u.pc+40 = a.b.entry+288 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,Bool.false_eq_true,if_false,if_true,target] at path
    exact ⟨_,path,rfl,(fun eq => nomatch eq),⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+252 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,if_true,if_neg (by decide : (1 : Address) ≠ 0),target] at path
    exact ⟨_,path,rfl,(fun eq => nomatch eq),⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def checkRetireLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+344,4,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+348,4,[]⟩]

theorem checkRetireScope (e : Loaded l a) : Scoped os.profile a.b (checkRetireLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 344)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 348)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkRetire (e : Loaded l a) (h : Active a s 344 n)
    (seqAt : Control.retire = .retire → reg s 24 = a.b.q.sequence.toBitVec)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate .retire) :
    ∃ t, Path engine os.profile a.b (checkRetireLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ (Control.retire = .retire → reg t 24 = a.b.q.sequence.toBitVec) ∧ Active a t (if permits gate .retire then 352 else 444) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.sp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.read64 (s.sp+56) = decision gate .retire := by
    rw [slot,Quic.TPWrite.ARM64.read_word _ _ valid]
    exact result
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst344 s
  have r0 := at_inst344 e h.frame h.live h.pc al (h.frame.read e _ _ (by
    rw [slot];exact .inr (.inr (.inr hit))))
  have p1 : u.pc = a.b.entry+348 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst348 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+344,4,[(.read,s.sp+56,8)]⟩] s u at r0
  rw [slot] at r0
  have path : Path engine os.profile a.b (checkRetireLog os.profile a.b) s (inst348 u) :=
    r0.append r1
  have value : reg u 0 = decision gate .retire := data
  rw [inst348,value,decision_eq,← show permits gate .retire = MayElicit.allowed {gate with needsReference := Control.need .retire} from rfl] at path
  cases allow : permits gate .retire
  · have target : u.pc+96 = a.b.entry+444 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,Bool.false_eq_true,if_false,if_true,target] at path
    exact ⟨_,path,rfl,seqAt,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+352 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,if_true,if_neg (by decide : (1 : Address) ≠ 0),target] at path
    exact ⟨_,path,rfl,seqAt,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def checkDataLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+500,4,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+504,4,[]⟩]

theorem checkDataScope (e : Loaded l a) : Scoped os.profile a.b (checkDataLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 500)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 504)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkData (e : Loaded l a) (h : Active a s 500 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate .data) :
    ∃ t, Path engine os.profile a.b (checkDataLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ (Control.data = .retire → reg t 24 = a.b.q.sequence.toBitVec) ∧ Active a t (if permits gate .data then 508 else 604) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.sp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.read64 (s.sp+56) = decision gate .data := by
    rw [slot,Quic.TPWrite.ARM64.read_word _ _ valid]
    exact result
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst500 s
  have r0 := at_inst500 e h.frame h.live h.pc al (h.frame.read e _ _ (by
    rw [slot];exact .inr (.inr (.inr hit))))
  have p1 : u.pc = a.b.entry+504 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst504 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+500,4,[(.read,s.sp+56,8)]⟩] s u at r0
  rw [slot] at r0
  have path : Path engine os.profile a.b (checkDataLog os.profile a.b) s (inst504 u) :=
    r0.append r1
  have value : reg u 0 = decision gate .data := data
  rw [inst504,value,decision_eq,← show permits gate .data = MayElicit.allowed {gate with needsReference := Control.need .data} from rfl] at path
  cases allow : permits gate .data
  · have target : u.pc+100 = a.b.entry+604 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,Bool.false_eq_true,if_false,if_true,target] at path
    exact ⟨_,path,rfl,(fun eq => nomatch eq),⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+508 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,if_true,if_neg (by decide : (1 : Address) ≠ 0),target] at path
    exact ⟨_,path,rfl,(fun eq => nomatch eq),⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def checkStreamsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+660,4,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+664,4,[]⟩]

theorem checkStreamsScope (e : Loaded l a) : Scoped os.profile a.b (checkStreamsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 660)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 664)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkStreams (e : Loaded l a) (h : Active a s 660 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes s.mem) (localPtr os.profile a.b 56) = decision gate .streams) :
    ∃ t, Path engine os.profile a.b (checkStreamsLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ (Control.streams = .retire → reg t 24 = a.b.q.sequence.toBitVec) ∧ Active a t (if permits gate .streams then 668 else 764) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr os.profile a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have slot : s.sp+56 = localPtr os.profile a.b 56 := by
    rw [h.sp];cases os <;> rfl
  have data : s.mem.read64 (s.sp+56) = decision gate .streams := by
    rw [slot,Quic.TPWrite.ARM64.read_word _ _ valid]
    exact result
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u := inst660 s
  have r0 := at_inst660 e h.frame h.live h.pc al (h.frame.read e _ _ (by
    rw [slot];exact .inr (.inr (.inr hit))))
  have p1 : u.pc = a.b.entry+664 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst664 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+660,4,[(.read,s.sp+56,8)]⟩] s u at r0
  rw [slot] at r0
  have path : Path engine os.profile a.b (checkStreamsLog os.profile a.b) s (inst664 u) :=
    r0.append r1
  have value : reg u 0 = decision gate .streams := data
  rw [inst664,value,decision_eq,← show permits gate .streams = MayElicit.allowed {gate with needsReference := Control.need .streams} from rfl] at path
  cases allow : permits gate .streams
  · have target : u.pc+100 = a.b.entry+764 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,Bool.false_eq_true,if_false,if_true,target] at path
    exact ⟨_,path,rfl,(fun eq => nomatch eq),⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u.pc+4 = a.b.entry+668 := by rw [p1,BitVec.add_assoc];rfl
    simp only [allow,if_true,if_neg (by decide : (1 : Address) ≠ 0),target] at path
    exact ⟨_,path,rfl,(fun eq => nomatch eq),⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def resultLog (p : Profile) (b : Buffers) : Control → List Event
  | .done => checkDoneLog p b
  | .response => checkResponseLog p b
  | .retire => checkRetireLog p b
  | .data => checkDataLog p b
  | .streams => checkStreamsLog p b

def emitAt : Control → Nat
  | .done => 140
  | .response => 252
  | .retire => 352
  | .data => 508
  | .streams => 668

def controlEnd : Control → Nat
  | .done => 188
  | .response => 288
  | .retire => 444
  | .data => 604
  | .streams => 764

theorem checkGate (e : Loaded l a) (ctx : GateContext) (h : AfterGate a s ctx) :
    ∃ t, Path engine os.profile a.b (resultLog os.profile a.b ctx.c) s t ∧
      t.mem = s.mem ∧ (ctx.c = .retire → reg t 24 = a.b.q.sequence.toBitVec) ∧ Active a t
        (if permits ctx.gate ctx.c then emitAt ctx.c else controlEnd ctx.c) ctx.n := by
  obtain ⟨c,gate,m,n⟩ := ctx
  cases c
  · exact checkDone e h.active h.result
  · exact checkResponse e h.active h.result
  · exact checkRetire e h.active h.sequence h.result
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

end Quic.AppFrames.ARM64
