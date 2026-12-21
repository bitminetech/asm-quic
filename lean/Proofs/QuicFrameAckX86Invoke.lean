import Proofs.QuicFrameAckDecoderRegions
import Proofs.QuicFrameAckX86CallSites

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .header => 94
  | .choose => 138
  | .first => 295
  | .extra => 476
  | .ecn => 648
  | .recover => 713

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
  have hit := g.linkSlot
  rw [childSP,st] at hit
  exact .inr (.inr (.inr hit))

theorem callScope (e : Loaded l a) (j : Call) :
    Scoped os.profile a.b [callEvent os.profile a.b j] := by
  refine Scoped.cons (e.geometry.observed (d := callOffset j) (w := 5)
    (by rw [size os];cases j <;> decide) (by decide)
    (singleAccess (x := (.write,a.b.fp os.profile-8,8)) (returnWord e))) .empty

def invoke (b : Buffers) (j : Call) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (resume b j), rip := b.child j.kind}

theorem invokePath (j : Call) (e : Loaded l a) {s : Cpu}
    (f : Framed a s) (pc : s.rip = a.b.entry + BitVec.ofNat 64 (callOffset j))
    (live : s.ms = none)
    (sp : s.regs.rsp = a.b.fp os.profile) (dest : canonical (a.b.child j.kind) = true) :
    Path engine os.profile a.b [callEvent os.profile a.b j] s (invoke a.b j s) := by
  cases j
  · have target : a.b.entry + (-240) = a.b.child (Call.header).kind :=
      Call.relocate .header e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst94 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-339) = a.b.child (Call.header).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .header := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst94 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-20368) = a.b.child (Call.choose).kind :=
      Call.relocate .choose e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst138 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-20511) = a.b.child (Call.choose).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .choose := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst138 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-58432) = a.b.child (Call.first).kind :=
      Call.relocate .first e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst295 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-58732) = a.b.child (Call.first).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .first := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst295 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-464) = a.b.child (Call.extra).kind :=
      Call.relocate .extra e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst476 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-945) = a.b.child (Call.extra).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .extra := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst476 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-240) = a.b.child (Call.ecn).kind :=
      Call.relocate .ecn e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst648 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-893) = a.b.child (Call.ecn).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .ecn := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst648 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-16864) = a.b.child (Call.recover).kind :=
      Call.relocate .recover e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst713 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-17582) = a.b.child (Call.recover).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .recover := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst713 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path

end Quic.FrameAck.X86_64
