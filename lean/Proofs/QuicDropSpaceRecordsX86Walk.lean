import Proofs.QuicDropSpaceRecordsX86Scalar
import Expected.QuicDropSpaceRecordsX86Plan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Public)
open Quic.RecordAt.X86_64 (ambient)
def Apart (a : Val) (m : Nat) (b : Val) (n : Nat) :=
  ∀ i < m, ∀ j < n, addr a i ≠ addr b j

def selected (i : Nat) := encodings[i]!.2.2

def walk (k : Public) : List Row → Cpu → Cpu → Prop
  | [], s, t => s = t
  | (i,e) :: tail, s, t => s.rip = site k i ∧ ReturnCanonical s i ∧ observe s (selected i) = e ∧
    walk k tail (scalar k.b.base s i) t

def Safe (b : Val) (xs : List Row) :=
  ∀ row ∈ xs, row.1 < 68 ∧ (∀ p n, row.2.2.2.2 = some (p,n) → Apart p n b 255)

theorem scalarDecoded (b : Val) (s : Cpu) (i : Fin encodings.length)
    (pc : s.rip = addr b (off i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have h : i.val < 68 := i.isLt
  by_cases h0 : i.val < 14
  · exact scalar0 b s i (by omega) pc live code ret
  by_cases h14 : i.val < 26
  · exact scalar14 b s i (by omega) pc live code ret
  by_cases h26 : i.val < 39
  · exact scalar26 b s i (by omega) pc live code ret
  by_cases h39 : i.val < 55
  · exact scalar39 b s i (by omega) pc live code ret
  exact scalar55 b s i (by omega) pc live code ret

theorem writeOther (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i < n, q ≠ addr p i) : (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    have head : q ≠ p := by simpa [addr] using apart 0 (by omega)
    unfold Mem.writeN
    rw [ih,Mem.read_write_ne _ _ _ _ head]
    intro i hi
    unfold addr at *
    rw [BitVec.add_assoc]
    change q ≠ p + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
    rw [← BitVec.ofNat_add]
    exact apart _ (by omega)

theorem scalarFrame (b : Val) (s : Cpu) (i : Nat) (hi : i < 68) :
    (scalar b s i).ms = s.ms ∧ ambient (scalar b s i) = ambient s := by
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [scalar,Regs.set,ambient,logic,shr,Cpu.undefBit,Oracle.draw,Flags.add,Flags.sub,
    Flags.fromResult,Flags.inc,Flags.logic]
  all_goals rfl

theorem scalarImage (b : Val) (s : Cpu) (i : Nat) (hi : i < 68) (img : Image b s.mem)
    (safe : ∀ p n, (observe s (selected i)).2.2.2 = some (p,n) → Apart p n b 255) :
    Image b (scalar b s i).mem := by
  intro j hj
  have bound : j < 255 := hj
  apply Eq.trans _ (img j hj)
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · rfl
  · rfl
  · rfl
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · rfl
  · rfl
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · rfl
  · rfl
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · rfl
  · rfl
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · refine writeOther _ _ _ _ 8 ?_
    intro l hl
    exact Ne.symm (safe _ _ (by simp [selected,encodings,observe,Ea.addr,Ea.offset,Regs.get,Scale.toVal]) l hl j bound)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

variable {k : Public} {s t : Cpu} {rows : List Row}

theorem segment (w : walk k rows s t) (safe : Safe k.b.base rows)
    (img : Image k.b.base s.mem) (live : s.ms = none) (code : CanonicalCode k.b.base) :
    Route k.b.base s (events rows) t ∧ Image k.b.base t.mem ∧ t.ms = none ∧ ambient t = ambient s := by
  induction rows generalizing s with
  | nil =>
    have eq : s = t := w
    subst t
    exact ⟨.done _,img,live,rfl⟩
  | cons row tail ih =>
    obtain ⟨i,e⟩ := row
    obtain ⟨pc,ret,obs,rest⟩ := w
    obtain ⟨hi,write⟩ := safe (i,e) List.mem_cons_self
    change i < 68 at hi
    have keep := scalarImage k.b.base s i hi img (by rw [obs];exact write)
    obtain ⟨run,frame⟩ := scalarFrame k.b.base s i hi
    obtain ⟨next,loaded,alive,same⟩ := ih rest (fun _ h => safe _ (List.mem_cons_of_mem _ h))
      keep (run.trans live)
    let fi : Fin encodings.length := ⟨i,hi⟩
    have pos : s.rip = addr k.b.base (off fi) := by
      rw [pc,site,off,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem (show i < offsets.length from hi)]
      rfl
    have see : observe s (inst fi) = e := by
      rw [← obs,selected,inst,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem fi.isLt]
      rfl
    have below : (s.rip-k.b.base).toNat < 255 := by
      rw [pos,addr,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat]
      have := offsetFits fi
      omega
    have head := Route.single live (fetchImage k.b.base s fi img pos) below
    rw [see,scalarDecoded k.b.base s fi pos live code ret] at head
    exact ⟨head.append next,loaded,alive,same.trans frame⟩

end Quic.DropSpaceRecords.X86_64
