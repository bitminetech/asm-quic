import Proofs.QuicTPWriteARM64Access
import Proofs.QuicTPIntARM64
import Proofs.QuicVlenARM64
import Proofs.QuicVputARM64

namespace Quic.TPWrite.ARM64.Frozen
open Arm64
open Quic.Baseline (Address)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.TPInt.ARM64

set_option maxRecDepth 8000
set_option maxHeartbeats 2200000

def Kept (s t : State) : Prop :=
  t.vregs = s.vregs ∧ MemoryFrame (fun p => (s.mem.perm p).x ≠ true) s.mem t.mem

variable {s t u : State} {base : Address}

theorem Kept.refl (s : State) : Kept s s := ⟨rfl,MemoryFrame.refl _ _⟩

theorem Kept.trans (a : Kept s t) (b : Kept t u) : Kept s u := by
  exact ⟨b.1.trans a.1,MemoryFrame.trans a.2 (MemoryFrame.weaken b.2
    (fun p h => by rw [← a.2.perm p]; exact h))⟩

theorem allAt (m : Memory) (p : Option Perm → Bool) (a : Address) (n : Nat)
    (h : m.allPerm p a n = true) (i : Nat) (hi : i < n) :
    p (m.perm (a + BitVec.ofNat 64 i)) = true := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    rw [Memory.allPerm,Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have eq := ih (a+1) h.2 i (by omega)
      rw [BitVec.add_assoc,BitVec.add_comm (1 : Address)] at eq
      rw [BitVec.ofNat_add]
      exact eq

theorem protectedByte {m : Memory} {a q : Address} {n : Nat}
    (w : m.canWrite a n = true) (x : ¬ (m.perm q).x ≠ true) :
    ∀ i < n, q ≠ a + BitVec.ofNat 64 i := by
  rintro i hi rfl
  have := allAt m (fun p => p.w && !p.x) a n w i hi
  apply x
  intro contra
  simp [contra] at this

theorem Kept.image (same : Kept s t) (h : TPInt.ARM64.HasImage base s.mem) :
    TPInt.ARM64.HasImage base t.mem := by
  intro i
  obtain ⟨align,ex,data⟩ := h i
  have bytes (j : Nat) (hj : j < 4) :
      t.mem.read8 (addr base i.val + BitVec.ofNat 64 j) =
      s.mem.read8 (addr base i.val + BitVec.ofNat 64 j) :=
    same.2.outside _ (fun no => no (allAt s.mem (·.x) _ 4 ex j hj))
  refine ⟨align,(same.2.executable _ _).trans ex,?_⟩
  rw [← data,Memory.read32,Memory.read32]
  simp only [bytes 0 (by decide),bytes 1 (by decide),bytes 2 (by decide),bytes 3 (by decide)]

theorem byte {m : Memory} (a : Address) (v : BitVec 8) (w : m.canWrite a 1 = true) :
    MemoryFrame (fun p => (m.perm p).x ≠ true) m (m.write8 a v) := by
  have r := Access.store8 (a := a) (v := v) (Access.keep m)
  refine ⟨fun q x => TlsAppend.ARM64.readUnchanged _ _ _ _ ?_,r.perm,r.readable⟩
  simpa using protectedByte w x 0 (by decide)

theorem word {m : Memory} (a v : Address) (w : m.canWrite a 8 = true) :
    MemoryFrame (fun p => (m.perm p).x ≠ true) m (m.write64 a v) := by
  have r := Access.store64 (a := a) (v := v) (Access.keep m)
  exact ⟨fun q x => Vlen.ARM64.write64_frame m a v q (protectedByte w x),r.perm,r.readable⟩

theorem pair {m : Memory} (a v u : Address) (w : m.canWrite a 8 = true)
    (w' : m.canWrite (a+8) 8 = true) :
    MemoryFrame (fun p => (m.perm p).x ≠ true) m ((m.write64 a v).write64 (a+8) u) := by
  have x := word a v w
  have y := word (m := m.write64 a v) (a+8) u ((x.writeable _ _).trans w')
  exact x.trans (y.weaken fun q h => by rw [← x.perm]; exact h)

theorem width (e : Vlen.ARM64.Entry base s) {trace}
    (ran : Vlen.ARM64.final base s = some (t,trace)) : Kept s t := by
  obtain ⟨u,run,post,vec⟩ := Vlen.ARM64.executionWithVectors base s e
  rw [ran] at run
  cases run
  refine ⟨vec,?_⟩
  rw [post.1]
  exact word _ _ e.writable

theorem writer (e : Vput.ARM64.Entry base s) {trace}
    (ran : Vput.ARM64.final base s = some (t,trace)) : Kept s t := by
  obtain ⟨vec,stores⟩ := Vput.ARM64.callerFrame e ran
  have h : Access.Retained s.mem t.mem :=
    stores (Access.Retained s.mem) (Access.keep _) (fun _ _ _ => Access.store8)
  refine ⟨vec,fun q x => Vput.ARM64.equal.memoryBounds _ _ e _ _ ran q ?_,h.perm,h.readable⟩
  intro i hi
  apply protectedByte e.writable x
  rcases Vput.ARM64.width_range (Vput.ARM64.value s) with h|h|h|h <;> omega

end Quic.TPWrite.ARM64.Frozen
