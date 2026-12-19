import Proofs.RISCV64ResidentWord
import Expected.QuicTlsAppendRISCV64
import Proofs.RISCV64WordRAM
import Proofs.QuicTlsAppendBaseline

noncomputable section
namespace Quic.TlsAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 100000
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

abbrev r (x : BitVec 5) : regidx := .Regidx x

def decodedAt : Nat → instruction
  | 0 => .LOAD (0, r 10, r 5, false, 8)
  | 4 => .LOAD (0, r 12, r 6, false, 8)
  | 8 => .UTYPE (2, r 7, .LUI)
  | 12 => .ITYPE (-752, r 7, r 7, .ADDI)
  | 16 => .BTYPE (64, r 5, r 7, .BLTU)
  | 20 => .RTYPE (r 5, r 7, r 7, .SUB)
  | 24 => .BTYPE (56, r 6, r 7, .BLTU)
  | 28 => .RTYPE (r 6, r 5, r 13, .ADD)
  | 32 => .ITYPE (8, r 10, r 14, .ADDI)
  | 36 => .RTYPE (r 5, r 14, r 14, .ADD)
  | 40 => .BTYPE (28, r 0, r 6, .BEQ)
  | 44 => .LOAD (0, r 11, r 15, true, 1)
  | 48 => .STORE (0, r 15, r 14, 1)
  | 52 => .ITYPE (1, r 11, r 11, .ADDI)
  | 56 => .ITYPE (1, r 14, r 14, .ADDI)
  | 60 => .ITYPE (-1, r 6, r 6, .ADDI)
  | 64 => .BTYPE (-20, r 0, r 6, .BNE)
  | 68 => .STORE (0, r 13, r 10, 8)
  | 72 => .ITYPE (0, r 0, r 10, .ADDI)
  | 76 => .JALR (0, r 1, r 0)
  | 80 => .ITYPE (1, r 0, r 10, .ADDI)
  | 84 => .JALR (0, r 1, r 0)
  | _ => .ITYPE (0, r 0, r 0, .ADDI)

private theorem runDecodeReg (word : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pauseEnabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem offsetsExact : offsets = [0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,68,72,76,80,84] := rfl

theorem offsetBound (i : Nat) (hi : i ∈ offsets) : i + 4 ≤ 88 ∧ i % 4 = 0 := by
  rw [offsetsExact] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem notCompressed (i : Nat) (hi : i ∈ offsets) : ¬ isRVC (halfword i) = true := by
  rw [offsetsExact] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem decodeImage (m : RAMMachine) (i : Nat) (hi : i ∈ offsets)
    (landing : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards (halfword (i+2) ++ halfword i)).run m = .ok (decodedAt i) m := by
  rw [offsetsExact] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_map, runDecodeReg,
       pauseEnabled, landing, ↓reduceIte]
     rfl)

theorem siteAligned (entry : Loaded l s) (i : Nat) (even : i % 2 = 0) :
    Sail.BitVec.access (atOffset l.actualEntry i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have entryEven : l.actualEntry.toNat % 2 = 0 := by have := entry.entryAligned; omega
  simp [atOffset, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (show 2 ∣ 2^64 by decide), Nat.add_mod, entryEven, even]

theorem siteAway (entry : Loaded l s) (i : Nat) (hi : i ∈ offsets) :
    atOffset l.actualEntry i ≠ continuation l := by
  intro eq
  apply entry.geometry.resume
  change (codeRegion .linuxRV (key l s)).Contains (continuation l)
  rw [← eq]
  apply inside_offset (entry.geometry.validReads (codeRegion .linuxRV (key l s)) (by simp [readLoans]))
  change i < 88
  have bound := (offsetBound i hi).1
  omega

theorem decodeFetched (entry : Loaded l s) (frame : ResidentFrame s.footprint s.machine m)
    (i : Nat) (hi : i ∈ offsets) (pc : m.regs.get? .PC = some (atOffset l.actualEntry i)) :
    fetchDecode.run m = .ok (some (decodedAt i)) m := by
  have even : i % 2 = 0 := by have := (offsetBound i hi).2; omega
  have fetched := fetch_from_mapping (atOffset l.actualEntry i) (halfword i) (halfword (i+2))
    pc (siteAligned entry i even) (zca_of_frame frame.protectedFrame entry.misa)
    (initialFetchGranules_to_fetchGranules (entry.fetchGrant m frame i hi))
  have landing := landing_disabled_of_frame frame.protectedFrame entry.misa entry.senvcfg entry.menvcfg entry.user
  simp only [fetchDecode, run_bind, fetched, notCompressed i hi, Bool.false_eq_true, if_false, decodeImage m i hi landing, run_pure]

def plain (base : Word) (i : Nat) : Access := ⟨atOffset base i, 4, none, none⟩
def readAt (base : Word) (i : Nat) (p : Word) (n : Nat) : Access := ⟨atOffset base i, 4, some (p,n), none⟩
def writeAt (base : Word) (i : Nat) (p : Word) (n : Nat) : Access := ⟨atOffset base i, 4, none, some (p,n)⟩

def Shell (m t : RAMMachine) : Prop := {t with regs := m.regs, mem := m.mem} = m

theorem Shell.trans {a b c : RAMMachine} (ab : Shell a b) (bc : Shell b c) : Shell a c := by
  unfold Shell at *
  exact (congrArg (fun t : RAMMachine => {t with regs := a.regs, mem := a.mem}) bc).trans ab

inductive Segment (resume : Word) : RAMMachine → List Access → RAMMachine → Prop where
  | atEnd (m : RAMMachine) : Segment resume m [] m
  | next : m.regs.get? .PC ≠ some resume → fetchedStep.run m = .ok (some e) t →
      Shell m t → Segment resume t es u → Segment resume m (e :: es) u

theorem Segment.join (p : Segment resume m es t) (q : Segment resume t fs u) :
    Segment resume m (es ++ fs) u := by
  induction p with
  | atEnd => exact q
  | next near step fr _ ih => exact .next near step fr (ih q)

theorem Segment.appendTo (p : Segment resume m es t) (q : Steps resume t fs u) :
    Steps resume m (es ++ fs) u := by
  induction p with
  | atEnd => exact q
  | next near step _ _ ih => exact .step near step (ih q)

theorem Segment.shell (p : Segment resume m es t) : Shell m t := by
  induction p with
  | atEnd => rfl
  | next _ _ h _ ih => exact h.trans ih

theorem deterministic (a : Steps resume s xs t) (b : Steps resume s ys u) :
    xs = ys ∧ t = u := by
  induction a generalizing ys u with
  | returned _ reached =>
    cases b with
    | returned => exact ⟨rfl,rfl⟩
    | step away => exact (away reached).elim
  | step away st _ ih =>
    cases b with
    | returned _ reached => exact (away reached).elim
    | step _ st' rest =>
      have eq := EStateM.Result.ok.inj (st.symm.trans st')
      cases Option.some.inj eq.1
      cases eq.2
      rcases ih rest with ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩

def staged (base : Word) (m : RAMMachine) (i : Nat) := put m .nextPC (atOffset base (i+4))
def retired (m : RAMMachine) (pc : Word) := put m .PC pc

theorem afterStaging {s : Guest} (fr : ResidentFrame s.footprint s.machine m) :
    ResidentFrame s.footprint s.machine (staged base m i) :=
  resident_trans fr (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem stagePC (h : m.regs.get? .PC = some p) : (staged base m i).regs.get? .PC = some p :=
  (read_put_other _ _ _ _ (by decide)).trans h

theorem stageReg {rg : Register} {v : RegisterType rg} (h : m.regs.get? rg = some v) (away : rg ≠ .nextPC) :
    (staged base m i).regs.get? rg = some v :=
  (read_put_other _ _ _ _ away).trans h

theorem stepOne (entry : Loaded l s) (fr : ResidentFrame s.footprint s.machine m)
    (i : Nat) (hi : i ∈ offsets) (pc : m.regs.get? .PC = some (atOffset l.actualEntry i))
    (ins : instruction) (decode : decodedAt i = ins)
    (obs : (observe ins).run m = .ok e m)
    (effect : (execute ins).run (staged l.actualEntry m i) = .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some dest) (shape : Shell m after) :
    Segment (continuation l) m [e] (retired after dest) := by
  have dec := decodeFetched entry fr i hi pc
  rw [decode] at dec
  have exec : (retireDecoded execute 4 ins).run m = .ok true (retired after dest) := by
    apply retire_decoded execute 4 ins _ dest pc _ next
    simpa only [staged, ← offset_add] using effect
  have step : fetchedStep.run m = .ok (some e) (retired after dest) := by
    simp only [fetchedStep, run_bind, dec, obs, exec, if_true, run_pure]
  exact .next (fun eq => siteAway entry i hi (Option.some.inj (pc.symm.trans eq))) step shape (.atEnd _)

end Quic.TlsAppend.RISCV64
