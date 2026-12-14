import Expected.QuicShellInitARM64
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.ShellInit.ARM64

open Arm64 hiding TraceEvent
open Quic.ShellSockaddr (Address OS TraceEvent Within Apart)
open Quic.CloseTimer.ARM64 (word_roundtrip write64_readOutside write64_canRead)

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def saveBase (s : State) := s.sp - 96
def slot (s : State) (i : Nat) := saveBase s + BitVec.ofNat 64 (8 * i)
def saved (s : State) (i : Nat) :=
  s.readReg64 (.gpr (BitVec.ofNat 5 (if i < 2 then 29+i else 17+i)))

structure Scope where
  cpu : State
  extent : Nat

def Writable (b : Scope) (p : Address) : Prop :=
  Within (saveBase b.cpu) 96 p ∨ (required ≤ b.extent ∧ Count (b.cpu.readReg64 .x0) p)

structure Safe (b : Scope) (first last : Memory) : Prop where
  outside : ∀ p, ¬ Writable b p → last.cells p = first.cells p
  perms : ∀ p, last.perm p = first.perm p

theorem Safe.refl (b : Scope) (m : Memory) : Safe b m m :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem Safe.byte {b first last} (f : Safe b first last) (p : Address) (v : BitVec 8)
    (touch : Writable b p) : Safe b first (last.write8 p v) := by
  constructor
  · intro a no
    have neq : a ≠ p := fun eq => no (eq ▸ touch)
    simpa only [Memory.write8, neq, if_false] using f.outside a no
  · intro a
    by_cases eq : a = p
    · subst a
      rw [← f.perms p]
      cases h : last.cells p with
      | none => simp [Memory.write8, Memory.rawPerm, Memory.perm, h]
      | some pair =>
        rcases pair with ⟨perm, value⟩
        cases perm <;> simp [Memory.write8, Memory.rawPerm, Memory.perm, Perm.rwx, h]
    · rw [← f.perms a]
      simp only [Memory.perm, Memory.write8, eq, if_false]

theorem withinOffset (p : Address) {off n i total : Nat} (hi : i < n) (fit : off+n ≤ total) :
    Within p total ((p+BitVec.ofNat 64 off) + BitVec.ofNat 64 i) := by
  refine ⟨off+i, by omega, ?_⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem Safe.writeSized {b first last} (f : Safe b first last) (p : Address)
    (sz : MemWidth) (v : Address)
    (grant : ∀ i, i < sz.bytes → Writable b (p + BitVec.ofNat 64 i)) :
    Safe b first (last.writeSized sz p v) := by
  cases sz <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64]
  · apply f.byte
    simpa using grant 0 (by decide)
  · apply (f.byte _ _ (grant 0 (by decide))).byte
    exact grant 1 (by decide)
  · apply (((f.byte _ _ (grant 0 (by decide))).byte _ _ (grant 1 (by decide))).byte _ _
      (grant 2 (by decide))).byte
    exact grant 3 (by decide)
  · apply (((((((f.byte _ _ (grant 0 (by decide))).byte _ _ (grant 1 (by decide))).byte _ _
      (grant 2 (by decide))).byte _ _ (grant 3 (by decide))).byte _ _ (grant 4 (by decide))).byte _ _
      (grant 5 (by decide))).byte _ _ (grant 6 (by decide))).byte
    exact grant 7 (by decide)

theorem allPerm_congr {first last : Memory} (p : Address) (n : Nat) (check : Option Perm → Bool)
    (perms : ∀ i, i < n → last.perm (p+BitVec.ofNat 64 i) = first.perm (p+BitVec.ofNat 64 i)) :
    last.allPerm check p n = first.allPerm check p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have head : last.perm p = first.perm p := by simpa using perms 0 (by omega)
    have tail : last.allPerm check (p+1#64) n = first.allPerm check (p+1#64) n := by
      apply ih
      intro i hi
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using perms (1+i) (by omega)
    simp [Memory.allPerm, head, tail]

theorem noLazy_congr {first last : Memory} (p : Address) (n : Nat)
    (cells : ∀ i, i < n → last.cells (p+BitVec.ofNat 64 i) = first.cells (p+BitVec.ofNat 64 i)) :
    last.allNoLazyFree p n = first.allNoLazyFree p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have head : last.cells p = first.cells p := by simpa using cells 0 (by omega)
    have tail : last.allNoLazyFree (p+1#64) n = first.allNoLazyFree (p+1#64) n := by
      apply ih
      intro i hi
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using cells (1+i) (by omega)
    simp [Memory.allNoLazyFree, Memory.isLazyFree, head, tail]

theorem Safe.canWrite {b first last} (f : Safe b first last) (p : Address) (n : Nat) :
    last.canWrite p n = first.canWrite p n :=
  allPerm_congr p n _ (fun _ _ => f.perms _)

theorem Safe.canExec {b first last} (f : Safe b first last) (p : Address) (n : Nat) :
    last.canExec p n = first.canExec p n :=
  allPerm_congr p n _ (fun _ _ => f.perms _)

theorem Safe.readSized {b first last} (f : Safe b first last) (p : Address) (sz : MemWidth)
    (safe : ∀ a, Within p sz.bytes a → ¬ Writable b a) :
    last.readSized sz false p = first.readSized sz false p := by
  have eq (i : Nat) (hi : i < sz.bytes) :
      last.read8 (p+BitVec.ofNat 64 i) = first.read8 (p+BitVec.ofNat 64 i) := by
    unfold Memory.read8
    rw [f.outside _ (safe _ ⟨i, hi, rfl⟩)]
  cases sz
  · simp [Memory.readSized, show last.read8 p = first.read8 p by simpa using eq 0 (by decide)]
  · simp only [Memory.readSized, Memory.read16, eq 0 (by decide), eq 1 (by decide)]
  · simp only [Memory.readSized, Memory.read32, eq 0 (by decide), eq 1 (by decide),
      eq 2 (by decide), eq 3 (by decide)]
  · simp only [Memory.readSized, Memory.read64, eq 0 (by decide), eq 1 (by decide),
      eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide), eq 6 (by decide),
      eq 7 (by decide)]


structure Storage (s : State) (n : Nat) (m : Memory) (k : Nat) : Prop where
  safe : Safe ⟨s,n⟩ s.mem m
  readable : ∀ p, s.mem.canRead p 8 = true → m.canRead p 8 = true
  header : m.read64 (s.readReg64 .x0) = s.mem.read64 (s.readReg64 .x0)
  restore : ∀ i, i < k → m.read64 (slot s i) = saved s i

theorem initialStorage (s : State) (n : Nat) : Storage s n s.mem 0 :=
  ⟨Safe.refl _ _,fun _ h => h,rfl,fun i hi => by omega⟩

theorem inStack (s : State) (k : Nat) (bound : k < 12) (i : Nat) (hi : i < 8) :
    Within (saveBase s) 96 (slot s k + BitVec.ofNat 64 i) :=
  withinOffset _ hi (by omega : 8 * k + 8 ≤ 96)

theorem countInside {s : State} {n : Nat} (ok : required ≤ n)
    {a} (hit : Count (s.readReg64 .x0) a) : Within (s.readReg64 .x0) n a := by
  obtain ⟨i,hi,rfl⟩ := hit
  unfold required at ok
  refine ⟨8+i,by omega,?_⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem Storage.push {os base s n k m} (e : Entry os base n s)
    (f : Storage s n m k) (hk : k < 12) :
    Storage s n (m.write64 (slot s k) (saved s k)) (k+1) := by
  refine ⟨f.safe.writeSized (slot s k) .X64 (saved s k)
    (fun i hi => Or.inl (inStack s k hk i hi)),fun p h => write64_canRead _ _ _ _ _ (f.readable p h),?_,?_⟩
  · rw [write64_readOutside, f.header]
    intro i hi j hj eq
    exact e.geometry.separate _ ⟨i,Nat.lt_of_lt_of_le hi e.geometry.header,eq.symm⟩ (inStack s k hk j hj)
  · intro i hi
    by_cases same : i = k
    · subst i; exact word_roundtrip _ _ _
    rw [write64_readOutside, f.restore i (by omega)]
    intro j hj l hl eq
    unfold slot at eq
    rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
    have v := congrArg (fun p : Address => (p - saveBase s).toNat) eq
    simp only [BitVec.add_comm (saveBase s), BitVec.add_sub_cancel,BitVec.toNat_ofNat] at v
    omega

theorem Storage.clear {os base s n m} (e : Entry os base n s) (ok : required ≤ n)
    (f : Storage s n m 12) : Storage s n (m.write64 (s.readReg64 .x0 + 8) 0) 12 := by
  refine ⟨f.safe.writeSized _ .X64 0 (fun i hi => Or.inr ⟨ok,i,hi,rfl⟩),
    fun p h => write64_canRead _ _ _ _ _ (f.readable p h),?_,?_⟩
  · rw [write64_readOutside, f.header]
    intro i hi j hj eq
    have add : (8 : Address) = BitVec.ofNat 64 8 := rfl
    rw [BitVec.add_assoc,add,← BitVec.ofNat_add] at eq
    have v := congrArg (fun p : Address => (p - s.readReg64 .x0).toNat) eq
    simp only [BitVec.add_comm (s.readReg64 .x0), BitVec.add_sub_cancel,BitVec.toNat_ofNat] at v
    omega
  · intro i hi
    rw [write64_readOutside, f.restore i hi]
    intro j hj l hl eq
    exact e.geometry.separate _ (countInside (s := s) ok ⟨l,hl,eq⟩) (inStack s i hi j hj)

theorem Safe.outsideFrame {s : State} {n : Nat} {m : Memory} (f : Safe ⟨s,n⟩ s.mem m) :
    Frame n (s.readReg64 .x0) (saveBase s) 96 s.mem.read8 m.read8 := by
  intro p stack out
  unfold Memory.read8
  rw [f.outside _ (fun h => h.elim stack (fun h => out h.1 h.2))]

theorem writtenCount (s : State) (m : Memory) (n : Nat) :
    Written n (s.readReg64 .x0) (m.write64 (s.readReg64 .x0 + 8) 0).read8 := by
  intro _ i
  rcases i with ⟨i,hi⟩
  have cases8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64,Memory.write8,Memory.read8,BitVec.add_assoc]

def atSite (base : Address) (i : Nat) := base + BitVec.ofNat 64 (4*i)

theorem Fetched.append {p : Program} {s t u : State} {a b : List TraceEvent}
    (left : Fetched p s a t) (right : Fetched p t b u) : Fetched p s (a ++ b) u := by
  induction left with
  | done => exact right
  | next run fetch _ ih => exact .next run fetch (ih right)

theorem frameFetch {os base n s m} (e : Entry os base n s)
    (f : Safe ⟨s,n⟩ s.mem m) (i : Fin (words os).length) :
    (program os base).fetchMem m (atSite base i) = decode (words os)[i.val] := by
  obtain ⟨aligned, executable, word⟩ := e.image i
  have safe (p : Address) (within : Within (atSite base i) 4 p) :
      ¬ Writable ⟨s,n⟩ p := by
    obtain ⟨j, hj, eq⟩ := within
    have code : Within base (4 * (words os).length) p := by
      refine ⟨4*i.val+j, by have hi := i.isLt; omega, eq.trans ?_⟩
      rw [atSite, BitVec.ofNat_add, BitVec.add_assoc]
    rintro (stack | ⟨ok,hit⟩)
    · exact e.geometry.codeStack p stack code
    · exact e.geometry.codeCtx p (countInside (s := s) ok hit) code
  change (atSite base i).toNat % 4 = 0 at aligned
  change s.mem.canExec (atSite base i) 4 = true at executable
  change s.mem.read32 (atSite base i) = _ at word
  have exec := (f.canExec (atSite base i) 4).trans executable
  have word' : m.read32 (atSite base i) = (words os)[i.val] := by
    have read := f.readSized (atSite base i) .W32 safe
    have eq := congrArg (fun v : BitVec 64 => v.setWidth 32) read
    simp [Memory.readSized, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le,
      show 32 ≤ 64 by decide] at eq
    exact eq.trans word
  have noHook : (program os base).externAt? (atSite base i) = none := rfl
  simp [Program.fetchMem, noHook, aligned, exec, word']

theorem retired {os base n s t u i event stepIndex}
    (e : Entry os base n s) (f : Safe ⟨s,n⟩ s.mem t.mem)
    (run : t.status = .Running) (pc : t.pc = atSite base stepIndex)
    (bound : stepIndex < (words os).length)
    (decoded : decode (words os)[stepIndex] = some i)
    (seen : observe t i = event) (eval : (program os base).evalInst i t = u) :
    Fetched (program os base) t [event] u := by
  have fetch : (program os base).fetchMem t.mem t.pc = some i := by
    rw [pc]
    exact (frameFetch e f ⟨stepIndex, bound⟩).trans decoded
  rw [← seen]
  have tail : Fetched (program os base) ((program os base).evalInst i t) [] u :=
    eval.symm ▸ .done u
  exact .next run fetch tail

theorem save (p : Program) (s : State) (r r' : Reg) (off : Address)
    (align : s.spAligned = true) (lo : s.mem.canWrite (s.sp + off) 8 = true)
    (hi : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    p.evalInst (.stp .W64 r r' (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 r)).write64
        (s.sp + off + 8) (s.readReg64 r'))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [align]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

theorem savePre (p : Program) (s : State) (r r' : Reg) (off : Address)
    (align : s.spAligned = true) (lo : s.mem.canWrite (s.sp + off) 8 = true)
    (hi : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    p.evalInst (.stp .W64 r r' (.PreIndex .sp off)) s =
      ((s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 r)).write64
        (s.sp + off + 8) (s.readReg64 r'))).writeReg64 .sp (s.sp + off)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [align]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

theorem alignedMask (w : Address) (h : w.toNat % 16 = 0) : w &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change w.toNat &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem saveAligned (s : State) (h : s.sp.toNat % 16 = 0) :
    (saveBase s).toNat % 16 = 0 := by
  unfold saveBase
  rw [BitVec.toNat_sub]
  have bounded := s.sp.isLt
  change (2^64 - 96 + s.sp.toNat) % 2^64 % 16 = 0
  omega

def restorePair (s : State) (a b : Reg) (address : Address) : State :=
  (s.writeReg64 a (s.mem.read64 address)).writeReg64 b (s.mem.read64 (address + 8))

theorem readPair (p : Program) (s : State) (off : Address) (a b : Reg)
    (aligned : s.spAligned = true) (lo : s.mem.canRead (s.sp + off) 8 = true)
    (hi : s.mem.canRead (s.sp + off + 8) 8 = true) :
    p.evalInst (.ldp .W64 false a b (.Offset .sp off)) s =
      (restorePair s a b (s.sp + off)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

theorem readLast (p : Program) (s : State)
    (aligned : s.spAligned = true) (lo : s.mem.canRead s.sp 8 = true)
    (hi : s.mem.canRead (s.sp + 8) 8 = true) :
    p.evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s =
      (restorePair (s.writeReg64 .sp (s.sp + 96)) (.gpr 29) .lr s.sp).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl


end Quic.ShellInit.ARM64
