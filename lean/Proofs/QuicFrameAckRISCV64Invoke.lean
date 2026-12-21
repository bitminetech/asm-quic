import Proofs.QuicFrameAckDecoderRegions
import Proofs.QuicFrameAckRISCV64CallSites

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

variable {origin : RAMMachine}
variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def callOffset : Call → Nat
  | .header => 76
  | .choose => 100
  | .first => 214
  | .extra => 326
  | .ecn => 426
  | .recover => 468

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
  have bound : callOffset j ≤ 468 := by cases j <;> decide
  refine Scoped.cons (e.geometry.observed (d := callOffset j)
    (by change callOffset j + _ ≤ 536; omega) fw.1 noAccess) .empty

theorem invokePath (j : Call) (e : Loaded l a) (atCall : At (origin := origin) (a := a) l s (callOffset j))
    (dest : (a.b.child j.kind).toNat % 4 = 0) :
    let t := callStep l.actualEntry (callOffset j) (a.b.child j.kind) s
    Path engine .linuxRV a.b [callEvent a.b j] s t ∧
      t.regs.get? .PC = some (a.b.child j.kind) ∧ CallFrame (origin := origin) a t ∧
      t.regs.get? .x1 = some (resume a.b j) := by
  cases j
  · have target : a.b.entry + (-208) = a.b.child (Call.header).kind :=
      Call.relocate .header e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst76 s (e.controls _ atCall.frame).2.2) (-284) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-17328) = a.b.child (Call.choose).kind :=
      Call.relocate .choose e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst100 s (e.controls _ atCall.frame).2.2) (-17428) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-48432) = a.b.child (Call.first).kind :=
      Call.relocate .first e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst214 s (e.controls _ atCall.frame).2.2) (-48646) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-400) = a.b.child (Call.extra).kind :=
      Call.relocate .extra e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst326 s (e.controls _ atCall.frame).2.2) (-726) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-208) = a.b.child (Call.ecn).kind :=
      Call.relocate .ecn e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst426 s (e.controls _ atCall.frame).2.2) (-634) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path
  · have target : a.b.entry + (-14000) = a.b.child (Call.recover).kind :=
      Call.relocate .recover e.incoming.1 e.located e.link (by decide +kernel)
    obtain ⟨ran,pc,f,ra⟩ := one_call e atCall (by decide +kernel) rfl
      (inst468 s (e.controls _ atCall.frame).2.2) (-14468) rfl _ (by
        rw [BitVec.add_assoc];exact target) dest
    have path := ran.path
    rw [← e.located.entry] at path
    refine ⟨?_,pc,f,ra⟩
    rw [← e.located.entry]
    exact path

end Quic.FrameAck.RISCV64
