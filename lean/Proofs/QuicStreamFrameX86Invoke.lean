import Proofs.QuicStreamFrameX86CallSites

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 8500000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .gate => 69
  | .streamID => 136
  | .streamOffset => 160
  | .dataSize => 277
  | .reader => 328
  | .addRef => 453
  | .elicit => 462

def resume (b : Buffers) (j : Call) := b.entry + BitVec.ofNat 64 (callOffset j + 5)

theorem resume_eq (e : Loaded l a) (j : Call) :
    resume a.b j = continuation (a.calls (j.index os.profile)) :=
  j.resumed e.incoming.1 e.located e.link (next := callOffset j + 5)
    (by cases os <;> cases j <;> decide +kernel)

def callEvent (p : Profile) (b : Buffers) (j : Call) : Event :=
  ⟨b.entry + BitVec.ofNat 64 (callOffset j),5,[(.write,b.fp p-8,8)]⟩

theorem returnWord (e : Loaded l a) :
    writes os.profile a.b (a.b.fp os.profile-8) 8 := by
  have g := e.geometry
  have st : os.profile.stack = 8 := by cases os <;> rfl
  have n : (a.b.fp os.profile - 8).toNat = (a.b.fp os.profile).toNat - 8 := by
    have h := g.nested_sp
    rw [st] at h
    exact h
  have := g.below
  refine .inr (.inr (.inr ?_))
  simp only [Quic.HeapFree.Registered.inside,Buffers.scratch,n,g.stack_nat,g.fp_nat]
  unfold writable depth at *
  omega

theorem callScope (e : Loaded l a) (j : Call) :
    Scoped os.profile a.b [callEvent os.profile a.b j] := by
  refine Scoped.cons (e.geometry.observed (d := callOffset j) (w := 5)
    (by rw [size os];cases j <;> decide) (by decide)
    (singleAccess (x := (.write,a.b.fp os.profile-8,8)) (returnWord e))) .empty

def invoke (b : Buffers) (j : Call) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rsp := s.regs.rsp-8},
    mem := s.mem.writeSize .q (s.regs.rsp-8) (resume b j), rip := b.child j.kind}

theorem invokePath (j : Call) (e : Loaded l a) {s : Cpu}
    (f : Framed a s) (pc : s.rip = a.b.entry + BitVec.ofNat 64 (callOffset j))
    (live : s.ms = none)
    (sp : s.regs.rsp = a.b.fp os.profile) (dest : canonical (a.b.child j.kind) = true) :
    Path engine os.profile a.b [callEvent os.profile a.b j] s (invoke a.b j s) := by
  cases j
  · have target : a.b.entry + (-5088) = a.b.child (Call.gate).kind :=
      Call.relocate .gate e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst69 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-5162) = a.b.child (Call.gate).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .gate := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst69 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-69184) = a.b.child (Call.streamID).kind :=
      Call.relocate .streamID e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst136 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-69325) = a.b.child (Call.streamID).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .streamID := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst136 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-69184) = a.b.child (Call.streamOffset).kind :=
      Call.relocate .streamOffset e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst160 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-69349) = a.b.child (Call.streamOffset).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .streamOffset := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst160 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-69072) = a.b.child (Call.dataSize).kind :=
      Call.relocate .dataSize e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst277 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-69354) = a.b.child (Call.dataSize).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .dataSize := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst277 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (576) = a.b.child (Call.reader).kind :=
      Call.relocate .reader e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst328 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(243) = a.b.child (Call.reader).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .reader := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst328 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-4896) = a.b.child (Call.addRef).kind :=
      Call.relocate .addRef e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst453 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-5354) = a.b.child (Call.addRef).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .addRef := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst453 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-4912) = a.b.child (Call.elicit).kind :=
      Call.relocate .elicit e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst462 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-5379) = a.b.child (Call.elicit).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .elicit := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst462 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path

end Quic.StreamFrame.X86_64
