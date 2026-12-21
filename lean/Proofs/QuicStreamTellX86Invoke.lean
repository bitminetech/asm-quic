import Proofs.QuicStreamTellX86CallSites

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def callOffset : Call → Nat
  | .openRoom => 86
  | .openAction => 139
  | .openStream => 175
  | .openConn => 191
  | .dataRoom => 270
  | .dataAction => 351
  | .dataStream => 388
  | .moveData => 420
  | .releaseBlock => 480
  | .finRoom => 570
  | .finAction => 623
  | .finStream => 659
  | .resetRoom => 695
  | .resetAction => 748
  | .resetStream => 784
  | .ackRoom => 846
  | .ackAction => 899
  | .ackStream => 935
  | .credit => 976
  | .release => 1113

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
  rw [st]
  omega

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
  · have target : a.b.entry + (-49968) = a.b.child (Call.openRoom).kind :=
      Call.relocate .openRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst86 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50059) = a.b.child (Call.openRoom).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .openRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst86 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-50064) = a.b.child (Call.openAction).kind :=
      Call.relocate .openAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst139 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50208) = a.b.child (Call.openAction).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .openAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst139 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-49472) = a.b.child (Call.openStream).kind :=
      Call.relocate .openStream e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst175 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-49652) = a.b.child (Call.openStream).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .openStream := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst175 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-49568) = a.b.child (Call.openConn).kind :=
      Call.relocate .openConn e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst191 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-49764) = a.b.child (Call.openConn).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .openConn := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst191 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-49968) = a.b.child (Call.dataRoom).kind :=
      Call.relocate .dataRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst270 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50243) = a.b.child (Call.dataRoom).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .dataRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst270 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-50064) = a.b.child (Call.dataAction).kind :=
      Call.relocate .dataAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst351 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50420) = a.b.child (Call.dataAction).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .dataAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst351 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-49472) = a.b.child (Call.dataStream).kind :=
      Call.relocate .dataStream e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst388 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-49865) = a.b.child (Call.dataStream).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .dataStream := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst388 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-51104) = a.b.child (Call.moveData).kind :=
      Call.relocate .moveData e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst420 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-51529) = a.b.child (Call.moveData).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .moveData := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst420 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-50752) = a.b.child (Call.releaseBlock).kind :=
      Call.relocate .releaseBlock e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst480 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-51237) = a.b.child (Call.releaseBlock).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .releaseBlock := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst480 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-49968) = a.b.child (Call.finRoom).kind :=
      Call.relocate .finRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst570 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50543) = a.b.child (Call.finRoom).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .finRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst570 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-50064) = a.b.child (Call.finAction).kind :=
      Call.relocate .finAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst623 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50692) = a.b.child (Call.finAction).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .finAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst623 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-49472) = a.b.child (Call.finStream).kind :=
      Call.relocate .finStream e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst659 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50136) = a.b.child (Call.finStream).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .finStream := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst659 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-49968) = a.b.child (Call.resetRoom).kind :=
      Call.relocate .resetRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst695 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50668) = a.b.child (Call.resetRoom).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .resetRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst695 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-50064) = a.b.child (Call.resetAction).kind :=
      Call.relocate .resetAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst748 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50817) = a.b.child (Call.resetAction).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .resetAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst748 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-49472) = a.b.child (Call.resetStream).kind :=
      Call.relocate .resetStream e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst784 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50261) = a.b.child (Call.resetStream).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .resetStream := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst784 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-49968) = a.b.child (Call.ackRoom).kind :=
      Call.relocate .ackRoom e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst846 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50819) = a.b.child (Call.ackRoom).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .ackRoom := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst846 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-50064) = a.b.child (Call.ackAction).kind :=
      Call.relocate .ackAction e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst899 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50968) = a.b.child (Call.ackAction).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .ackAction := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst899 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-49472) = a.b.child (Call.ackStream).kind :=
      Call.relocate .ackStream e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst935 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-50412) = a.b.child (Call.ackStream).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .ackStream := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst935 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (1152) = a.b.child (Call.credit).kind :=
      Call.relocate .credit e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst976 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(171) = a.b.child (Call.credit).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .credit := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst976 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path
  · have target : a.b.entry + (-3872) = a.b.child (Call.release).kind :=
      Call.relocate .release e.incoming.1 e.located e.link (by cases os <;> decide +kernel)
    have path := at_inst1113 e f live pc (by rw [target];exact dest)
    have addr : s.rip+5+(-4990) = a.b.child (Call.release).kind := by
      rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact target
    have ret : s.rip+5 = resume a.b .release := by
      rw [pc,BitVec.add_assoc];rfl
    unfold inst1113 at path
    rw [addr,ret] at path
    unfold callEvent
    rw [← pc,← sp]
    exact path

end Quic.StreamTell.X86_64
