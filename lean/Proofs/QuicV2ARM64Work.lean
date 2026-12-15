import Proofs.QuicV2ARM64FirstShort
import Proofs.QuicV2ARM64Finish
import Proofs.QuicCvPutARM64Memory
import Expected.QuicV2ARM64Baseline

namespace Quic.V2.ARM64
open Arm64 hiding TraceEvent
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes width)
open Quic.Vget.ARM64 (OS Fetched Entry expectedTrace)
open Registered (Public)

set_option maxHeartbeats 2800000
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false

open Quic.CvPut.ARM64 (wordReadPerm wordPerm readPermPreserved permUnchanged writePermUnchanged)
variable {s : State} {m : Memory} {os : OS}

structure Work (s : State) (m : Memory) : Prop where
  same : ∀ p, (∀ i, 96 ≤ i → i < 136 → p ≠ relativeAddress (frameBase s) i) →
    m.cells p = (frameMemory s).cells p
  perm : m.perm = s.mem.perm
  read : ∀ {q n}, s.mem.canRead q n = true → m.canRead q n = true

theorem workStart (s : State) : Work s (frameMemory s) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · simp only [frameMemory,saveOrder,List.foldl_cons,List.foldl_nil,wordPerm]
  · intro q n h
    simp only [frameMemory,saveOrder,List.foldl_cons,List.foldl_nil]
    repeat apply wordReadPerm
    exact h

theorem Work.write (w : Work s m) {p n} (h : s.mem.canWrite p n = true) :
    m.canWrite p n = true := (writePermUnchanged w.perm p n).trans h

theorem Work.put (w : Work s m) (off : Nat) (lo : 96 ≤ off) (hi : off ≤ 128) (v : Word) :
    Work s (m.write64 (frameBase s + BitVec.ofNat 64 off) v) := by
  refine ⟨?_,(wordPerm ..).trans w.perm,fun h => wordReadPerm _ _ _ _ _ (w.read h)⟩
  intro p far
  apply Eq.trans _ (w.same p far)
  apply Quic.Vget.ARM64.stableCell
  intro i hi
  simpa only [relativeAddress,BitVec.ofNat_add,BitVec.add_assoc] using far (off+i) (by omega) (by omega)

theorem Work.putByte (w : Work s m) (off : Nat) (hi : off < 8) (v : BitVec 8) :
    Work s (m.write8 (frameBase s + 96 + BitVec.ofNat 64 off) v) := by
  refine ⟨?_,(funext (permUnchanged m _ v)).trans w.perm,fun h => readPermPreserved _ _ _ _ _ (w.read h)⟩
  intro p far
  have no : p ≠ frameBase s + 96 + BitVec.ofNat 64 off := by
    simpa only [relativeAddress,BitVec.ofNat_add,BitVec.add_assoc] using far (96+off) (by omega) (by omega)
  simp only [Memory.write8,if_neg no,w.same p far]

theorem Work.localMem (w : Work s m) : Local s m := by
  intro p no
  exact (w.same p (fun i _ hi => no i (by omega))).trans
    (frameOutside s p (fun i hi => no i (by omega)))

theorem Work.span (w : Work s m) {p n} (apart : Apart p n (frameBase s) 144) :
    ∀ i < n, m.cells (relativeAddress p i) = s.mem.cells (relativeAddress p i) :=
  fun i hi => w.localMem _ (apart i hi)

def Loaded (base : Word) (ws : List (BitVec 32)) (m : Memory) :=
  ∀ i : Fin ws.length, let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = ws[i.val]

theorem Work.image (w : Work s m) (base : Word) (ws : List (BitVec 32))
    (h : Loaded base ws s.mem) (far : Apart base (4 * ws.length) (frameBase s) 144) :
    Loaded base ws m := by
  intro i
  let p := base + BitVec.ofNat 64 (4 * i.val)
  have stable (j : Nat) (hj : j < 4) :
      m.cells (p + BitVec.ofNat 64 j) = s.mem.cells (p + BitVec.ofNat 64 j) := by
    have bound := i.isLt
    simpa only [relativeAddress,p,BitVec.ofNat_add,BitVec.add_assoc] using
      w.span far (4*i.val+j) (by omega)
  obtain ⟨perm, _⟩ := Quic.Vget.ARM64.stableAll p 4 stable
  obtain ⟨aligned, executable, stored⟩ := h i
  change p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = ws[i.val]
  change s.mem.canExec p 4 = true at executable
  change s.mem.read32 p = ws[i.val] at stored
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec,perm] using executable
  · simpa only [Memory.read32,Memory.read8,stable 0 (by decide),stable 1 (by decide),
      stable 2 (by decide),stable 3 (by decide)] using stored

theorem Work.body {a : Call os} (w : Work a.s m) : Loaded a.l.actualEntry words m :=
  w.image _ _ a.entry.image a.frameBody

theorem Work.decoder {a : Call os} (w : Work a.s m) :
    Quic.Vget.ARM64.HasImage (a.l.actualEntry-57008) m :=
  w.image _ Quic.Vget.ARM64.words a.entry.leafImage a.entry.frameCode

theorem shiftNe {x : Word} {i j : Nat} (hi : i < 144) (hj : j < 144) (ne : i ≠ j) :
    relativeAddress x i ≠ relativeAddress x j := by
  intro eq
  have h := congrArg (· - x) eq
  simp only [relativeAddress,BitVec.add_comm x,BitVec.add_sub_cancel] at h
  have nat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : j < 2^64)] at nat
  exact ne nat

theorem Work.saved (w : Work s m) {r off} (here : (r,off) ∈ savedRegisters) :
    m.read64 (frameBase s + off) = s.readReg64 (.gpr r) := by
  have bound : off.toNat ≤ 88 := by
    simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at here
    rcases here with h|h|h|h|h|h|h|h|h|h|h|h <;> rcases h with ⟨_,rfl⟩ <;> decide
  refine Eq.trans (equalRead64 _ ?_) (frameRestore s r off here)
  intro i hi
  apply w.same
  intro j lo hj
  simpa only [relativeAddress,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_assoc] using
    shiftNe (x := frameBase s) (i := off.toNat+i) (j := j) (by omega) (by omega) (by omega)

theorem Work.reject {a : Call os} {t : State} (w : Work a.s t.mem)
    (stack : t.sp = frameBase a.s) (run : t.status = .Running) : RejectEntry a.l.actualEntry t := by
  refine ⟨run,alignedNat t (by rw [stack];exact a.entry.frameAligned),w.body,?_⟩
  intro r off h
  rw [stack]
  have bound : off.toNat ≤ 88 := by
    simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with e|e|e|e|e|e|e|e|e|e|e|e <;> rcases e with ⟨_,rfl⟩ <;> decide
  have eq (i : Nat) (hi : i < 8) :
      t.mem.cells (frameBase a.s + off + BitVec.ofNat 64 i) =
      (frameMemory a.s).cells (frameBase a.s + off + BitVec.ofNat 64 i) := by
    apply w.same
    intro j lo hj
    simpa only [relativeAddress,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_assoc] using
      shiftNe (x := frameBase a.s) (i := off.toNat+i) (j := j) (by omega) (by omega) (by omega)
  obtain ⟨perm,lazy⟩ := Quic.Vget.ARM64.stableAll _ _ eq
  rw [Memory.canRead,perm,lazy]
  exact a.entry.savesReadable r off h

def storePair (m : Memory) (fp w v : Word) :=
  (m.write64 (fp+112) w).write64 (fp+120) v

theorem Work.pair (w : Work s m) (n v : Word) :
    Work s (storePair m (frameBase s) n v) :=
  (w.put 112 (by decide) (by decide) n).put 120 (by decide) (by decide) v

theorem readOther (m : Memory) (fp v : Word) (i j : Nat)
    (hi : i ≤ 136) (hj : j ≤ 136) (sep : i+8 ≤ j ∨ j+8 ≤ i) :
    (m.write64 (relativeAddress fp j) v).read64 (relativeAddress fp i) =
    m.read64 (relativeAddress fp i) := by
  apply equalRead64
  intro k hk
  exact Quic.Vget.ARM64.stableCell _ _ _ _ (relativeWordApart fp i j hi hj sep k hk)

theorem readPair (m : Memory) (fp n v : Word) :
    (storePair m fp n v).read64 (fp+112) = n ∧
    (storePair m fp n v).read64 (fp+120) = v ∧
    (storePair m fp n v).read64 (fp+128) = m.read64 (fp+128) :=
  ⟨(readOther _ fp v 112 120 (by decide) (by decide) (by decide)).trans (read64_write64 ..),
    read64_write64 ..,
    (readOther _ fp v 128 120 (by decide) (by decide) (by decide)).trans
      (readOther m fp n 128 112 (by decide) (by decide) (by decide))⟩

theorem plus8 (x : Word) : relativeAddress (x+112) 8 = x+120 := by
  simp [relativeAddress,BitVec.add_assoc]

end Quic.V2.ARM64
