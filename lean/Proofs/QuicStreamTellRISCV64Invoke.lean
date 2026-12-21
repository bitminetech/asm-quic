import Proofs.QuicStreamTellRISCV64CallSites

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def callOffset : Call → Nat
  | .openRoom => 90
  | .openAction => 120
  | .openStream => 142
  | .openConn => 154
  | .dataRoom => 220
  | .dataAction => 268
  | .dataStream => 290
  | .moveData => 310
  | .releaseBlock => 366
  | .finRoom => 456
  | .finAction => 482
  | .finStream => 504
  | .resetRoom => 544
  | .resetAction => 574
  | .resetStream => 596
  | .ackRoom => 644
  | .ackAction => 674
  | .ackStream => 694
  | .credit => 726
  | .release => 854

def resume (b : Buffers) (j : Call) := b.entry + BitVec.ofNat 64 (callOffset j + 4)

theorem resume_eq (e : Loaded l a) (j : Call) :
    resume a.b j = continuation (a.calls (j.index .linuxRV)) :=
  j.resumed e.incoming.1 e.located e.link (next := callOffset j + 4)
    (by cases j <;> decide +kernel)

def callEvent (b : Buffers) (j : Call) : Event :=
  let pc := address b.entry (callOffset j)
  ⟨pc,fetchWidth pc (callOffset j),[]⟩

theorem callScope (e : Loaded l a) (j : Call) :
    Scoped .linuxRV a.b [callEvent a.b j] := by
  have fw : 0 < fetchWidth (address a.b.entry (callOffset j)) (callOffset j) ∧
      fetchWidth (address a.b.entry (callOffset j)) (callOffset j) ≤ 4 := by
    unfold fetchWidth; split <;> decide
  have bound : callOffset j ≤ 854 := by cases j <;> decide
  refine Scoped.cons (e.geometry.observed (d := callOffset j)
    (by change callOffset j + _ ≤ 900; omega) fw.1 noAccess) .empty

theorem invokePath (j : Call) (e : Loaded l a) (atCall : At (a := a) l s (callOffset j))
    (dest : (a.b.child j.kind).toNat % 4 = 0) :
    let t := callStep l.actualEntry (callOffset j) (a.b.child j.kind) s
    Path engine .linuxRV a.b [callEvent a.b j] s t ∧
      t.regs.get? .PC = some (a.b.child j.kind) ∧ CallFrame a t ∧
      t.regs.get? .x1 = some (resume a.b j) := by
  cases j
  · have target : a.b.entry + (-41904) = a.b.child (Call.openRoom).kind :=
      Call.relocate .openRoom e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst90 s (e.controls _ atCall.frame).2.2) (-41994) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41984) = a.b.child (Call.openAction).kind :=
      Call.relocate .openAction e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst120 s (e.controls _ atCall.frame).2.2) (-42104) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41360) = a.b.child (Call.openStream).kind :=
      Call.relocate .openStream e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst142 s (e.controls _ atCall.frame).2.2) (-41502) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41456) = a.b.child (Call.openConn).kind :=
      Call.relocate .openConn e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst154 s (e.controls _ atCall.frame).2.2) (-41610) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41904) = a.b.child (Call.dataRoom).kind :=
      Call.relocate .dataRoom e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst220 s (e.controls _ atCall.frame).2.2) (-42124) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41984) = a.b.child (Call.dataAction).kind :=
      Call.relocate .dataAction e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst268 s (e.controls _ atCall.frame).2.2) (-42252) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41360) = a.b.child (Call.dataStream).kind :=
      Call.relocate .dataStream e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst290 s (e.controls _ atCall.frame).2.2) (-41650) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-42960) = a.b.child (Call.moveData).kind :=
      Call.relocate .moveData e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst310 s (e.controls _ atCall.frame).2.2) (-43270) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-42560) = a.b.child (Call.releaseBlock).kind :=
      Call.relocate .releaseBlock e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst366 s (e.controls _ atCall.frame).2.2) (-42926) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41904) = a.b.child (Call.finRoom).kind :=
      Call.relocate .finRoom e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst456 s (e.controls _ atCall.frame).2.2) (-42360) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41984) = a.b.child (Call.finAction).kind :=
      Call.relocate .finAction e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst482 s (e.controls _ atCall.frame).2.2) (-42466) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41360) = a.b.child (Call.finStream).kind :=
      Call.relocate .finStream e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst504 s (e.controls _ atCall.frame).2.2) (-41864) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41904) = a.b.child (Call.resetRoom).kind :=
      Call.relocate .resetRoom e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst544 s (e.controls _ atCall.frame).2.2) (-42448) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41984) = a.b.child (Call.resetAction).kind :=
      Call.relocate .resetAction e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst574 s (e.controls _ atCall.frame).2.2) (-42558) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41360) = a.b.child (Call.resetStream).kind :=
      Call.relocate .resetStream e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst596 s (e.controls _ atCall.frame).2.2) (-41956) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41904) = a.b.child (Call.ackRoom).kind :=
      Call.relocate .ackRoom e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst644 s (e.controls _ atCall.frame).2.2) (-42548) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41984) = a.b.child (Call.ackAction).kind :=
      Call.relocate .ackAction e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst674 s (e.controls _ atCall.frame).2.2) (-42658) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-41360) = a.b.child (Call.ackStream).kind :=
      Call.relocate .ackStream e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst694 s (e.controls _ atCall.frame).2.2) (-42054) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (1024) = a.b.child (Call.credit).kind :=
      Call.relocate .credit e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst726 s (e.controls _ atCall.frame).2.2) (298) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-3552) = a.b.child (Call.release).kind :=
      Call.relocate .release e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst854 s (e.controls _ atCall.frame).2.2) (-4406) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path

end Quic.StreamTell.RISCV64
