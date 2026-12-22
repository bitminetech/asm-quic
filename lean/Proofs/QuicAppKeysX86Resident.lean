import Expected.QuicAppKeysX86Outcome
import Proofs.QuicAppKeysX86Stable
import Proofs.QuicAppKeysX86Restore
import Proofs.QuicAppKeysX86Secret
import Proofs.QuicAppKeysX86Next
import Proofs.QuicAppKeysX86Install
namespace Quic.AppKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.AppKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

open Quic.NextRxKeys.X86_64 (wordRead)

structure Resident (base : Val) (s t : Cpu) : Prop where
  live : t.ms = none
  df : t.flags.df = false
  stack : saved s t
  owner : t.regs.rbx = s.regs.rbx
  block : tls t = tls s
  frame : Outside (bottom s) 1808 (writable (pointers base s)) s.mem.read t.mem.read

theorem bottomNat (e : Entry base s) : (bottom s).toNat = s.regs.rsp.toNat-1800 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le (show (1800 : Val).toNat ≤ s.regs.rsp.toNat from e.stackLower)]
  rfl

theorem off (e : Entry base s) : stackFree s a ↔ ¬within (bottom s) 1808 a := by
  unfold stackFree outside within
  rw [bottomNat e]
  omega


theorem Resident.image (r : Resident base s t) (e : Entry base s) :
    readsImage t.mem.read base x86Image :=
  imageKept e (fun a h g => r.frame a ((off e).mp h) g)

theorem Resident.countEq (r : Resident base s t) (e : Entry base s) : count t = count s := by
  unfold count
  rw [r.block,wordRead,wordRead]
  apply congrArg BitVec.toNat
  apply Quic.InstallKeys.wordSame
  intro i hi
  apply r.frame.tls e.inputs
  all_goals
    change _ < 8 at hi
    have loc : (atByte (tls s+704+16) i).toNat = (tls s).toNat + (720+i) := by
      rw [BitVec.add_assoc]
      change (atByte (atByte (tls s) 720) i).toNat = _
      rw [Quic.HkdfExtract.plus]
      exact Quic.DeriveKeys.pos e.inputs.tls.bound (by omega)
    have hash := (locations e.inputs).hash
    change (tls s+616).toNat = (tls s).toNat+616 at hash
    simp only [within,pointers]
    omega

theorem Resident.roleEq (r : Resident base s t) (e : Entry base s) :
    t.mem.readSize .q (t.regs.rbx+16) = s.mem.readSize .q (s.regs.rbx+16) := by
  rw [r.owner,wordRead,wordRead]
  exact r.frame.role e.inputs

theorem Resident.allowed (r : Resident base s t) (e : Entry base s) :
    t.mem.readSize .q (t.regs.rbx+16) = 0 ∨ t.mem.readSize .q (t.regs.rbx+16) = 1 := by
  rw [r.roleEq e]
  exact e.allowed


theorem start (e : Entry base s) : Resident base s (afterPush .currentUnix s 6) := by
  refine ⟨e.running,e.forward,⟨fun i hi => savedWord e 6 (by decide) hi,?_⟩,rfl,rfl,?_⟩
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


theorem pushStable (e : Entry base s) {ret : Val}
    (mem : u.mem = t.mem.writeSize .q (spillAddress s 12) ret) :
    Stable (bottom s) 1808 t.mem.read u.mem.read := by
  intro a f
  rw [mem]
  apply writeAway e _ _ _ (by decide) (by decide)
  have := e.stackLower
  unfold within at f
  rw [bottomNat e] at f
  unfold outside
  omega

theorem Resident.store (r : Resident base s t) (e : Entry base s) (ret : Val)
    (mem : u.mem = t.mem.writeSize .q (spillAddress s 12) ret)
    (live : u.ms = none) (df : u.flags.df = false) (owner : u.regs.rbx = s.regs.rbx)
    (block : tls u = tls s) : Resident base s u := by
  refine ⟨live,df,⟨?_,?_⟩,owner,block,fun a h w => (pushStable e mem a h).trans (r.frame a h w)⟩
  · intro i hi
    rw [mem,read_other_word e _ _ (by omega) (by decide) (by omega)]
    exact r.stack.1 i hi
  · have eq := read_other_word (i:=0) (k:=12) e t.mem ret (by decide) (by decide) (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at eq
    rw [mem]
    exact eq.trans r.stack.2

def low (s : Cpu) (n : Nat) := spillAddress s 12 - BitVec.ofNat 64 n

theorem lower (e : Entry base s) {n : Nat} (fit : n ≤ 1704) :
    (low s n).toNat = s.regs.rsp.toNat-96-n := by
  have pos : (spillAddress s 12).toNat = s.regs.rsp.toNat-96 := slotNat e (by decide)
  have := e.stackLower
  have eq : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold low
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 n).toNat ≤ (spillAddress s 12).toNat; rw [pos,eq];omega),pos,eq]

theorem smaller (e : Entry base s) {n : Nat} (fit : n ≤ 1704) :
    Covers (bottom s) 1808 (low s n) (n+8) := by
  have := e.stackLower
  unfold Covers within
  rw [bottomNat e,lower e fit]
  intros
  omega

theorem disjoint (e : Entry base s) {a : Address} (w : writable (pointers base s) a) : stackFree s a := by
  let g := e.inputs
  apply (off e).mpr
  rcases w with (((hash|x|y)|k)|z)
  · exact (digest g).apart _ hash
  · exact (AppKeys.slot g .client).apart _ x
  · exact (AppKeys.slot g .server).apart _ y
  · exact g.conn.apart _ (changed g k).1
  · exact g.conn.apart _ (component (i:=1896) g.conn (by decide) (k:=48) (by decide) _ z)


def high (s : Cpu) (a : Val) :=
  a.toNat < s.regs.rsp.toNat-1800 ∨ s.regs.rsp.toNat-88 ≤ a.toNat

theorem Resident.advance (r : Resident base s t) (e : Entry base s)
    (stable : ∀ a, high s a → ¬writable (pointers base s) a → u.mem.read a = t.mem.read a) :
    saved s u ∧ Outside (bottom s) 1808 (writable (pointers base s)) s.mem.read u.mem.read := by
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

end Quic.AppKeys.X86_64
