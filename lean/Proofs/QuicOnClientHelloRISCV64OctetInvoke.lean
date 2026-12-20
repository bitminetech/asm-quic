import Expected.QuicOnClientHelloByteDecoder
import Proofs.QuicOnClientHelloRISCV64Truncated

noncomputable section
namespace Quic.OnClientHello.RISCV64.Octet
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def wordOffset : ByteField → Nat
  | .session => 120
  | .methods => 308
  | .method => 354
  | .versions => 644

def callOffset (k : ByteField) := wordOffset k + 20

def decoderSite (k : ByteField) : Site .linuxRV :=
  ⟨match k with | .session => 1 | .methods => 4 | .method => 5 | .versions => 9, by cases k <;> decide⟩

def distance : ByteField → BitVec 21
  | .session => -10908
  | .methods => -11096
  | .method => -11142
  | .versions => -11432

theorem decoderPresent : used .linuxRV .rd8 := by
  unfold used
  decide +kernel

theorem branchTarget (e : Loaded l a) (k : ByteField) :
    a.b.entry + BitVec.ofNat 64 (callOffset k) + sign_extend (m := 64) (distance k) =
      a.b.child .rd8 := by
  have delta : (callSite (decoderSite k)).entry - (linkMap .linuxRV).entry =
      BitVec.ofNat 64 (callOffset k) + sign_extend (m := 64) (distance k) := by cases k <;> rfl
  have child := e.located.child (decoderSite k)
  rw [show (callSite (decoderSite k)).kind = .rd8 by cases k <;> rfl] at child
  rw [child,(a.calls (decoderSite k)).entryIdentity,(e.link _).1,(e.link _).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc]
  exact slide _ _ _ _ delta

def resume (k : ByteField) (b : Buffers) := b.entry + BitVec.ofNat 64 (callOffset k + 4)

theorem resumeAddress (e : Loaded l a) (k : ByteField) :
    continuation (a.calls (decoderSite k)) = resume k a.b := by
  have off : (callSite (decoderSite k)).edge.site + BitVec.ofNat 64 (.linuxRV : Profile).callLength =
      (linkMap .linuxRV).entry + BitVec.ofNat 64 (callOffset k + 4) := by cases k <;> rfl
  have swap (x s d : Address) : x+s+d = x+d+s := by
    rw [BitVec.add_assoc,BitVec.add_comm s,← BitVec.add_assoc]
  rw [continuation,(a.calls (decoderSite k)).callIdentity,(e.link _).2.1,(e.link _).2.2,
    resume,e.located.entry,l.entryIdentity,e.incoming.1,swap,off,swap]

private theorem decoderReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem decoderOp (k : ByteField) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (callOffset k)).run s = .ok (.JAL (distance k,r 1)) s := by
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  cases k
  · change (encdec_backwards 0xd64fd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xca8fd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xc7afd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xb58fd0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,decoderReg,enabled,↓reduceIte]
    all_goals rfl

def callDecoder (k : ByteField) (a : Invocation) (s : RAMMachine) :=
  callStep a.b.entry (callOffset k) (a.b.child .rd8) s

theorem decoderStep (k : ByteField) (e : Loaded l a) (pc : At (a := a) l s (callOffset k)) :
    let t := callDecoder k a s
    Runs a [observe (address a.b.entry (callOffset k)) (callOffset k) s] s t ∧
      t.regs.get? .PC = some (a.b.child .rd8) ∧ CallFrame a t ∧
      t.regs.get? .x1 = some (resume k a.b) := by
  have child := e.located.child (decoderSite k)
  rw [show (callSite (decoderSite k)).kind = .rd8 by cases k <;> rfl] at child
  have aligned : (a.b.child .rd8).toNat % 4 = 0 := by
    rw [child,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,l.elfFixed (by simp)]
    cases k <;> decide +kernel
  have ran := one_call e pc (by cases k <;> decide +kernel) (by cases k <;> rfl)
    (decoderOp k s (e.controls _ pc.frame).2.2) (distance k) rfl _ (branchTarget e k) aligned
  rw [← e.located.entry] at ran
  exact ran

end Quic.OnClientHello.RISCV64.Octet
