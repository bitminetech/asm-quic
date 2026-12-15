import Proofs.QuicV2X86_64Safe
import Proofs.QuicV2Decode
import Proofs.QuicTPIntX86_64Width

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

open Quic.TPInt.X86_64 (read_write_word)
variable {os : OS} {a : Call os} {m : Mem}

theorem disjoint (p : Val) (i j l n : Nat) (hi : i+l ≤ 152) (hj : j+n ≤ 152)
    (sep : i+l ≤ j ∨ j+n ≤ i) :
    Apart (relativeAddress p i) l (relativeAddress p j) n := by
  intro r hr s hs
  rw [shift,shift]
  intro eq
  have off : BitVec.ofNat 64 (i+r) = BitVec.ofNat 64 (j+s) := BitVec.add_right_inj p |>.mp eq
  have h := congrArg BitVec.toNat off
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem readOther (m : Mem) (p : Val) (i j : Nat) (x : Val)
    (bounds : i ≤ 144 ∧ j ≤ 144) (sep : i+8 ≤ j ∨ j+8 ≤ i) :
    (m.writeSize .q (relativeAddress p j) x).readSize .q (relativeAddress p i) =
      m.readSize .q (relativeAddress p i) := by
  apply Mem.readN_congr
  intro r hr
  exact writeOther _ _ _ _ 8 (disjoint p i j 8 8 (by omega) (by omega) sep r hr)

def savedWords (s : Cpu) : List (Nat × Val) :=
  [(136,s.regs.rbx),(128,s.regs.rbp),(120,s.regs.r12),(112,s.regs.r13),(104,s.regs.r14),(96,s.regs.r15)]

def stores (m : Mem) (p : Val) (xs : List (Nat × Val)) :=
  xs.foldl (fun mem pair => mem.writeSize .q (relativeAddress p pair.1) pair.2) m

def saved (a : Call os) := stores a.s.mem (fp a.key) (savedWords a.s)

theorem savesCorrect (a : Call os) (off : Nat) (v : Val) (h : (off,v) ∈ savedWords a.s) :
    (saved a).readSize .q (relativeAddress (fp a.key) off) = v := by
  simp only [savedWords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  unfold saved stores
  simp only [savedWords,List.foldl_cons,List.foldl_nil]
  rcases h with h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩
  · rw [readOther _ _ 136 96 _ (by decide) (by decide),
      readOther _ _ 136 104 _ (by decide) (by decide),
      readOther _ _ 136 112 _ (by decide) (by decide),
      readOther _ _ 136 120 _ (by decide) (by decide),
      readOther _ _ 136 128 _ (by decide) (by decide),
      read_write_word]
  · rw [readOther _ _ 128 96 _ (by decide) (by decide),
      readOther _ _ 128 104 _ (by decide) (by decide),
      readOther _ _ 128 112 _ (by decide) (by decide),
      readOther _ _ 128 120 _ (by decide) (by decide),
      read_write_word]
  · rw [readOther _ _ 120 96 _ (by decide) (by decide),
      readOther _ _ 120 104 _ (by decide) (by decide),
      readOther _ _ 120 112 _ (by decide) (by decide),
      read_write_word]
  · rw [readOther _ _ 112 96 _ (by decide) (by decide),
      readOther _ _ 112 104 _ (by decide) (by decide),
      read_write_word]
  · rw [readOther _ _ 104 96 _ (by decide) (by decide),
      read_write_word]
  · rw [read_write_word]

def Work (a : Call os) (m : Mem) :=
  ∀ p, (∀ j < 96, p ≠ relativeAddress (fp a.key) j) → m.read p = (saved a).read p

theorem workSaved (a : Call os) : Work a (saved a) := fun _ _ => rfl

theorem Work.put (w : Work a m) (i : Nat) (hi : i+8 ≤ 96) (v : Val) :
    Work a (m.writeSize .q (relativeAddress (fp a.key) i) v) := by
  intro p far
  apply Eq.trans _ (w p far)
  apply writeOther
  intro j hj
  change j < 8 at hj
  rw [shift]
  exact far _ (by omega)

theorem Work.restore (w : Work a m) (i : Nat) (v : Val) (here : (i,v) ∈ savedWords a.s) :
    m.readSize .q (relativeAddress (fp a.key) i) = v := by
  have h : 96 ≤ i ∧ i ≤ 136 := by
    simp only [savedWords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at here
    omega
  refine Eq.trans ?_ (savesCorrect a i v here)
  apply Mem.readN_congr
  intro j hj
  apply w
  intro u hu
  change j < 8 at hj
  have no := disjoint (fp a.key) i 0 8 96 (by omega) (by decide) (by omega) j hj u hu
  simpa [relativeAddress] using no

theorem saveOutside (m : Mem) (base : Val) (xs : List (Nat × Val)) (p : Val)
    (bound : ∀ pair ∈ xs, pair.1 ≤ 136)
    (far : ∀ i < 144, p ≠ relativeAddress base i) : (stores m base xs).read p = m.read p := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    change (stores (m.writeSize .q (relativeAddress base x.1) x.2) base xs).read p = _
    rw [ih _ (fun y hy => bound _ (List.mem_cons_of_mem _ hy))]
    apply writeOther
    intro i hi
    change i < 8 at hi
    have := bound x List.mem_cons_self
    rw [shift]
    exact far _ (by omega)

theorem Work.outside (w : Work a m) (p : Val) (far : ∀ i < 144, p ≠ relativeAddress (fp a.key) i) :
    m.read p = a.s.mem.read p := by
  apply (w _ (fun i hi => far i (by omega))).trans
  exact saveOutside _ _ _ _ (by simp [savedWords]) far

theorem Work.link (w : Work a m) : m.readSize .q a.key.stack = a.key.resume := by
  have target : a.s.mem.readSize .q a.key.stack = a.key.resume := a.link
  rw [← target]
  apply Mem.readN_congr
  intro i hi
  apply w.outside
  intro j hj eq
  change i < 8 at hi
  unfold relativeAddress fp at eq
  bv_omega

theorem Work.body {s : Cpu} (w : Work a s.mem) : Image a.key.base s := by
  intro i hi
  refine Eq.trans (w.outside _ ?_) (a.imageAt i hi)
  exact fun j hj => Ne.symm (a.grants.frameBody j (by omega) i hi)

theorem Work.decoder (w : Work a m) :
    Quic.Vget.X86_64.memoryImage a.key.leaf m = Quic.Vget.X86_64.bytes := by
  apply Eq.trans _ (show Quic.Vget.X86_64.memoryImage a.key.leaf a.s.mem = _ from a.decoder)
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (w.outside _ (fun j hj =>
    Ne.symm (a.grants.frameLeaf j (by omega) i (List.mem_range.mp hi))))

theorem Work.extent (w : Work a m) : m.readSize .q a.key.count = a.key.extent := by
  change _ = a.s.mem.readSize .q a.key.count
  apply Mem.readN_congr
  intro i hi
  exact w.outside _ (fun j hj => a.grants.countFrame i hi j (by omega))

theorem Work.bytes (w : Work a m) : wireBytes a.key.extent m.read a.key.wire = a.bytes := by
  apply Decode.bytes_eq rfl
  exact fun i hi => w.outside _ (fun j hj => a.grants.wireFrame i hi j (by omega))

end Quic.V2.X86_64
