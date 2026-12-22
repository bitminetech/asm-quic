import Expected.QuicKeyUpdateX86Outcome
import Proofs.QuicKeyUpdateFinish
import Proofs.QuicInstallKeysX86Bridge
import Proofs.QuicKeyUpdateX86Restore
import Proofs.QuicAppKeysX86Secret
import Proofs.QuicAppKeysX86Next
import Proofs.QuicAppKeysX86Install
namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

open Quic.NextRxKeys.X86_64 (wordRead)

structure Resident (base : Val) (s t : Cpu) : Prop where
  live : t.ms = none
  df : t.flags.df = false
  stack : saved s t
  owner : t.regs.rbx = s.regs.rbx
  frame : Framed (bottom s) 1856 (pointers base s) s.mem.read t.mem.read

theorem bottomNat (e : Entry base s) : (bottom s).toNat = s.regs.rsp.toNat-1848 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le (show (1848 : Val).toNat ≤ s.regs.rsp.toNat from e.stackLower)]
  rfl

theorem off (e : Entry base s) : stackFree s a ↔ ¬within (bottom s) 1856 a := by
  unfold stackFree outside within
  rw [bottomNat e]
  omega


theorem Resident.image (r : Resident base s t) (e : Entry base s) :
    readsImage t.mem.read base x86Image :=
  imageKept e (fun a h g => r.frame a ((off e).mp h) g)

theorem Resident.roleEq (r : Resident base s t) (e : Entry base s) :
    t.mem.readSize .q (t.regs.rbx+16) = s.mem.readSize .q (s.regs.rbx+16) := by
  rw [r.owner,wordRead,wordRead]
  exact r.frame.roleEq e.inputs

theorem Resident.allowed (r : Resident base s t) (e : Entry base s) :
    t.mem.readSize .q (t.regs.rbx+16) = 0 ∨ t.mem.readSize .q (t.regs.rbx+16) = 1 := by
  rw [r.roleEq e]
  exact e.allowed


theorem start (e : Entry base s) : Resident base s (afterPush .currentUnix s 6) := by
  refine ⟨e.running,e.forward,⟨fun i hi => savedWord e 6 (by decide) hi,?_⟩,rfl,?_⟩
  · change (spills s 6).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
    apply read_word_unchanged
    intro i hi
    apply prologueAway e 6 (by decide)
    have := e.stackLower
    have := e.stackUpper
    unfold outside
    rw [offset_nat _ _ (by omega)]
    omega
  · intro a free _
    apply prologueAway e 6 (by decide)
    have := e.stackLower
    unfold within at free
    rw [bottomNat e] at free
    unfold outside
    omega


def low (s : Cpu) (n : Nat) := spillAddress s 18 - BitVec.ofNat 64 n

theorem lower (e : Entry base s) {n : Nat} (fit : n ≤ 1704) :
    (low s n).toNat = s.regs.rsp.toNat-144-n := by
  have pos : (spillAddress s 18).toNat = s.regs.rsp.toNat-144 := slotNat e (by decide)
  have := e.stackLower
  have eq : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold low
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 n).toNat ≤ (spillAddress s 18).toNat; rw [pos,eq];omega),pos,eq]

theorem smaller (e : Entry base s) {n : Nat} (fit : n ≤ 1704) :
    Covers (bottom s) 1856 (low s n) (n+8) := by
  have := e.stackLower
  unfold Covers within
  rw [bottomNat e,lower e fit]
  intros
  omega

theorem disjoint (e : Entry base s) {a : Address} (w : writable (pointers base s) a) : stackFree s a := by
  let g := e.inputs
  apply (off e).mpr
  rcases w with h|h|h
  · exact (g.span (i:=1608) (k:=96) (by decide) (by decide)).apart a h
  · exact (g.span (i:=1832) (k:=176) (by decide) (by decide)).apart a h
  · exact (g.span (i:=2016) (k:=8) (by decide) (by decide)).apart a h

def high (s : Cpu) (a : Val) :=
  a.toNat < s.regs.rsp.toNat-1848 ∨ s.regs.rsp.toNat-48 ≤ a.toNat

theorem Resident.advance (r : Resident base s t) (e : Entry base s)
    (stable : ∀ a, high s a → ¬writable (pointers base s) a → u.mem.read a = t.mem.read a) :
    saved s u ∧ Framed (bottom s) 1856 (pointers base s) s.mem.read u.mem.read := by
  have room := e.stackLower
  have keep (i : Nat) (hi : i ≤ 6) :
      u.mem.readSize .q (spillAddress s i) = t.mem.readSize .q (spillAddress s i) := by
    apply read_word_unchanged
    intro j hj
    have pos := slotByte e (n:=i) (by omega) hj
    apply stable
    · right;omega
    · intro w
      have sep := disjoint e w
      unfold stackFree outside at sep
      omega
  refine ⟨⟨fun i hi => (keep _ (by omega)).trans (r.stack.1 i hi),?_⟩,?_⟩
  · have z := keep 0 (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at z
    exact z.trans r.stack.2
  · intro a f w
    refine (stable a ?_ w).trans (r.frame a f w)
    unfold high
    unfold within at f
    rw [bottomNat e] at f
    omega

end Quic.KeyUpdate.X86_64
