import Expected.QuicNextRxKeysX86Outcome
import Proofs.QuicNextRxKeysX86Restore
import Proofs.QuicNextRxKeysMemory
import Proofs.QuicInstallKeysX86Bridge
namespace Quic.NextRxKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.NextRxKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}


structure Resident (base : Val) (s t : Cpu) : Prop where
  live : t.ms = none
  df : t.flags.df = false
  stack : saved s t
  owner : t.regs.rbx = s.regs.rbx
  frame : Outside (bottom s) 1712 s.mem.read t.mem.read

structure First (base : Val) (s t : Cpu) : Prop extends Resident base s t where
  pc : t.rip = expandPC base
  sp : t.regs.rsp = spillAddress s 22
  ret : Quic.ExpandLabel.X86_64.returnPC t = base+65
  params : Quic.ExpandLabel.X86_64.pointers t = expand (pointers base s) s.mem.read

structure Middle (base : Val) (s t : Cpu) : Prop extends Resident base s t where
  pc : t.rip = base+65
  sp : t.regs.rsp = s.regs.rsp-168
  secret : Quic.ExpandLabel.collect t.mem.read (tmp s) 32 = updated (input (pointers base s) s.mem.read)

structure Second (base : Val) (s t : Cpu) : Prop extends Resident base s t where
  pc : t.rip = childPC base
  sp : t.regs.rsp = spillAddress s 22
  ret : Quic.DeriveKeys.X86_64.returnPC t = base+82
  params : Quic.DeriveKeys.X86_64.pointers (childPC base) t = derive (pointers base s)
  secret : Quic.ExpandLabel.collect t.mem.read (tmp s) 32 = updated (input (pointers base s) s.mem.read)

structure Returned (base : Val) (s t : Cpu) : Prop where
  live : t.ms = none
  stack : saved s t
  owner : t.regs.rbx = s.regs.rbx
  pc : t.rip = base+82
  sp : t.regs.rsp = s.regs.rsp-168
  progress : Derived (bottom s) 1712 (pointers base s) s.mem.read t.mem.read

theorem bottomNat (e : Entry base s) : (bottom s).toNat = s.regs.rsp.toNat-1704 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le (show (1704 : Val).toNat ≤ s.regs.rsp.toNat from e.stackLower)]
  rfl

theorem off (e : Entry base s) : stackFree s a ↔ ¬within (bottom s) 1712 a := by
  unfold stackFree outside within
  rw [bottomNat e]
  omega

theorem tmpNat (e : Entry base s) : (tmp s).toNat = s.regs.rsp.toNat - 136 := slotNat e (n:=17) (by decide)

theorem lowNat (e : Entry base s) : (low s).toNat = s.regs.rsp.toNat - 1608 := by
  have h : 1608 ≤ s.regs.rsp.toNat := by have := e.stackLower;omega
  unfold low
  rw [BitVec.toNat_sub_of_le (show (1608 : Val).toNat ≤ s.regs.rsp.toNat from h)]
  rfl

theorem Resident.cell (r : Resident base s t) (e : Entry base s) (a : Val) (h : clear s a) :
    t.mem.read a = s.mem.read a := r.frame a ((off e).mp h.1)

theorem Resident.image (r : Resident base s t) (e : Entry base s) :
    readsImage t.mem.read base x86Image :=
  imageKept e (fun a h g => r.cell e a ⟨h,g⟩)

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
  · intro a free
    apply prologueAway e 6 (by decide)
    have := e.stackLower
    unfold within at free
    rw [bottomNat e] at free
    unfold outside
    omega

theorem Resident.store {j : Nat} (lower : 6 < j) (upper : j ≤ 22) (r : Resident base s t) (e : Entry base s) (ret : Val)
    (mem : u.mem = t.mem.writeSize .q (spillAddress s j) ret)
    (live : u.ms = none) (df : u.flags.df = false) (owner : u.regs.rbx = s.regs.rbx) : Resident base s u := by
  have same (a : Val) (far : ¬within (bottom s) 1712 a) : u.mem.read a = t.mem.read a := by
    rw [mem]
    apply writeAway e _ _ _ (by omega) upper
    have := e.stackLower
    unfold within at far
    rw [bottomNat e] at far
    unfold outside
    omega
  refine ⟨live,df,⟨?_,?_⟩,owner,fun a h => (same a h).trans (r.frame a h)⟩
  · intro i hi
    rw [mem,read_other_word e _ _ (by omega) upper (by omega)]
    exact r.stack.1 i hi
  · have eq := read_other_word (i:=0) (k:=j) e t.mem ret (by decide) upper (by omega)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at eq
    rw [mem]
    exact eq.trans r.stack.2

theorem readNBit (m : Mem) (a : Val) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) (word : 8 * byte + i < 64) :
    (m.readN a n).getLsbD (8 * byte + i) =
      (m.read (a + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing a byte with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases byte with
    | zero => simp [bit, show i < 64 by omega]
    | succ byte =>
      have ge : ¬8 * (byte + 1) + i < 8 := by omega
      have sub : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
      simp only [word, decide_true, ge, decide_false, Bool.not_false, Bool.true_and, sub,
        BitVec.getLsbD_of_ge (m.read a) _ (by omega : 8 ≤ 8 * (byte + 1) + i), Bool.or_false]
      rw [ih _ _ (by omega) (by omega), BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem wordRead (m : Mem) (p : Val) : m.readSize .q p = Quic.CrxTouches.Registered.read64 m.read p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have b : i / 8 < 8 := by omega
  change (m.readN p 8).getLsbD i = _
  rw [← h, readNBit _ _ _ _ _ b (by omega) (by omega), h]
  unfold Quic.CrxTouches.Registered.read64
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons, List.foldl_nil]
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have bands : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨
      (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega
  rcases bands with small | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ |
      ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | lo <;>
    (simp (disch := omega) only [decide_eq_true, decide_eq_false, BitVec.getLsbD_of_ge,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]
     congr 1
     all_goals first | omega | (rw [show i/8 = 0 by omega]; simp) | (congr 3; omega))


end Quic.NextRxKeys.X86_64
