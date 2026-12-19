import Proofs.QuicTPReadRISCV64CIDInput
import Proofs.QuicTPReadCIDLeases

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def cidSite (k : Identity) : Site .linuxRV :=
  ⟨match k with | .original => 3 | .initial => 5 | .retry => 6, by cases k <;> decide⟩

def cidOffset : Identity → Nat
  | .original => 596
  | .initial => 768
  | .retry => 856

theorem afterPass (k : Identity) : passSite k + 12 = cidOffset k := by
  cases k <;> rfl

def cidDistance : Identity → BitVec 21
  | .original => -644
  | .initial => -816
  | .retry => -904

theorem cidPresent : used .linuxRV .cid := by
  unfold used
  decide +kernel

theorem cidTarget (e : Loaded l a) (k : Identity) :
    a.b.entry + BitVec.ofNat 64 (cidOffset k) + sign_extend (m := 64) (cidDistance k) =
      a.b.child .cid := by
  have delta : (callSite (cidSite k)).entry - (linkMap .linuxRV).entry =
      BitVec.ofNat 64 (cidOffset k) + sign_extend (m := 64) (cidDistance k) := by cases k <;> rfl
  have child := e.located.child (cidSite k)
  rw [show (callSite (cidSite k)).kind = .cid by cases k <;> rfl] at child
  rw [child,(a.calls (cidSite k)).entryIdentity,(e.link _).1,(e.link _).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc]
  exact slide _ _ _ _ delta

def cidResume (k : Identity) (b : Buffers) := b.entry + BitVec.ofNat 64 (cidOffset k + 4)

theorem cidResumeAddress (e : Loaded l a) (k : Identity) :
    continuation (a.calls (cidSite k)) = cidResume k a.b := by
  have off : (callSite (cidSite k)).edge.site + BitVec.ofNat 64 (.linuxRV : Profile).callLength =
      (linkMap .linuxRV).entry + BitVec.ofNat 64 (cidOffset k + 4) := by cases k <;> rfl
  have swap (x s d : Address) : x+s+d = x+d+s := by
    rw [BitVec.add_assoc,BitVec.add_comm s,← BitVec.add_assoc]
  rw [continuation,(a.calls (cidSite k)).callIdentity,(e.link _).2.1,(e.link _).2.2,
    cidResume,e.located.entry,l.entryIdentity,e.incoming.1,swap,off,swap]

private theorem cidReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem cidOp (k : Identity) (s : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt (cidOffset k)).run s = .ok (.JAL (cidDistance k,r 1)) s := by
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  cases k
  · change (encdec_backwards 0xd7dff0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,cidReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xcd1ff0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,cidReg,enabled,↓reduceIte]
    all_goals rfl
  · change (encdec_backwards 0xc79ff0ef).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only [pause,↓run_bind,↓run_pure,cidReg,enabled,↓reduceIte]
    all_goals rfl

def callCID (k : Identity) (a : Invocation) (s : RAMMachine) :=
  callStep a.b.entry (cidOffset k) (a.b.child .cid) s

theorem cidStep (k : Identity) (e : Loaded l a) (pc : At (a := a) l s (cidOffset k)) :
    let t := callCID k a s
    Runs a [observe (address a.b.entry (cidOffset k)) (cidOffset k) s] s t ∧
      t.regs.get? .PC = some (a.b.child .cid) ∧ CallFrame a t ∧
      t.regs.get? .x1 = some (cidResume k a.b) := by
  have child := e.located.child (cidSite k)
  rw [show (callSite (cidSite k)).kind = .cid by cases k <;> rfl] at child
  have aligned : (a.b.child .cid).toNat % 4 = 0 := by
    rw [child,(a.calls _).entryIdentity,(e.link _).1,(e.link _).2.2,l.elfFixed (by simp)]
    cases k <;> decide +kernel
  have ran := one_call e pc (by cases k <;> decide +kernel) (by cases k <;> rfl)
    (cidOp k s (e.controls _ pc.frame).2.2) (cidDistance k) rfl _ (cidTarget e k) aligned
  rw [← e.located.entry] at ran
  exact ran

end Quic.TPRead.RISCV64
