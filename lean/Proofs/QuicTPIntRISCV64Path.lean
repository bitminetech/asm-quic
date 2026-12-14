import Expected.QuicTPIntRISCV64Path
import Proofs.QuicTPIntRISCV64Admission

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {base : Address} {p : CallPlan} {s t : RAMMachine}

theorem sitePath (away : Away base p.target) {off : Nat} {b : Block}
    (tag : off < 368 ∧ blockAt off = b)
    (pc : s.regs.get? .PC = some (linkedAddress base off))
    (step : (retireFetched b.exec).run s = .ok true t) : Until base p s t := by
  have sub : (linkedAddress base off - base).toNat = off := by
    unfold linkedAddress
    rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := tag.1; omega)]
  refine .next ?_ ?_ (.done _)
  · intro eq
    have same := Option.some.inj (eq.symm.trans pc)
    have h := away.1
    rw [same,sub] at h
    exact (Nat.not_lt.mpr h) tag.1
  · simp only [advance,pc,Option.getD_some,sub,tag.1,if_true,tag.2,step]

theorem pathOfSteps (states : Nat → RAMMachine) (n : Nat)
    (steps : ∀ i : Fin n, Until base p (states i.val) (states (i.val+1))) :
    Until base p (states 0) (states n) := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact (ih (fun i => steps ⟨i.val,by omega⟩)).trans (steps ⟨n,by omega⟩)

private theorem skipPC {b : Address} {n : Nat} (apart : n ≤ (p.target-b).toNat) (i : Nat) (h : i < n) :
    p.target ≠ b + BitVec.ofNat 64 i := by
  intro eq
  rw [eq,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at apart
  exact (Nat.not_lt.mpr apart) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) h)

theorem widthPath (away : Away base p.target) (g : CallGrant s base p) :
    Until base p p.width.initial (widthReturn p.width) := by
  have e := (admitCall g).widthPlace.entry
  have dest := g.widthPlace.dest
  have pc := e.pc
  rw [dest] at pc
  obtain ⟨t,ran,_⟩ := Quic.Vlen.RISCV64.execution _ e
  have clear : p.target ∉ (Quic.Vlen.RISCV64.expectedOffsets p.width).map (Quic.Vlen.RISCV64.addr p.width) := by
    intro h
    obtain ⟨i,m,eq⟩ := List.mem_map.mp h
    have small : i < 48 := by
      unfold Quic.Vlen.RISCV64.expectedOffsets at m
      repeat' split at m
      all_goals simp at m; omega
    unfold Quic.Vlen.RISCV64.addr at eq
    rw [dest] at eq
    exact skipPC away.2.1 i small eq.symm
  have notLocal : ¬ (callTarget base 0-base).toNat < 368 := by
    change ¬ (base-0x48b0#64-base).toNat < 368
    bv_omega
  refine .next ?_ ?_ (.done _)
  · rw [pc]
    intro eq
    have h := away.2.1
    rw [← Option.some.inj eq,BitVec.sub_self] at h
    contradiction
  · simp only [advance,pc,Option.getD_some,notLocal,if_false,if_true,widthReturn]
    unfold Quic.Vlen.RISCV64.final at *
    rw [ran]
    simp [clear]

private theorem writerClear (c : Quic.Vput.RISCV64.EntryContext) (h : 82 ≤ (p.target-c.base).toNat)
    (w : Nat) (ok : Bool) :
    Quic.Vput.RISCV64.Observation.fetch p.target ∉ (Quic.Vput.RISCV64.classifyTrace c w ++
      Quic.Vput.RISCV64.postTrace c w ok) := by
  have ne (i : Nat) (hi : i < 82) : p.target ≠ Quic.Vput.RISCV64.addr c i := skipPC h i hi
  have nz : p.target ≠ c.base := by simpa [Quic.Vput.RISCV64.addr] using ne 0 (by decide)
  have tail (n : Nat) : Quic.Vput.RISCV64.Observation.fetch p.target ∉ Quic.Vput.RISCV64.encodeTrace c n := by
    induction n with
    | zero => simp (disch := decide) [Quic.Vput.RISCV64.encodeTrace,Quic.Vput.RISCV64.finishTrace,ne]
    | succ n ih => simp (disch := decide) [Quic.Vput.RISCV64.encodeTrace,Quic.Vput.RISCV64.blockTrace,ne,ih]
  unfold Quic.Vput.RISCV64.classifyTrace Quic.Vput.RISCV64.postTrace
  try dsimp only
  (repeat' split) <;> simp (disch := decide) [Quic.Vput.RISCV64.capacityTrace,Quic.Vput.RISCV64.finishTrace,
    Quic.Vput.RISCV64.launchTrace,tail,ne,nz]

theorem indexAt (base : Address) (k : Fin 3) :
    writerIndex base (callResume base (writerCallIndex k)) = k := by
  have ks := (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 from by decide) k
  unfold writerIndex
  rcases ks with rfl | rfl | rfl
  · exact if_pos rfl
  · rw [if_neg (by change base + 140#64 + 4 ≠ base + 66#64 + 4; bv_omega)]
    exact if_pos rfl
  · rw [if_neg (by change base + 214#64 + 4 ≠ base + 66#64 + 4; bv_omega),
      if_neg (by change base + 214#64 + 4 ≠ base + 140#64 + 4; bv_omega)]

theorem writerPath (away : Away base p.target) (g : CallGrant s base p) (k : Fin 3) :
    Until base p (p.stage k).leaf.initial (writerReturn (p.stage k).leaf) := by
  obtain ⟨_,st⟩ := (admitCall g).stages k
  obtain ⟨_,grant⟩ := g.stages k
  have e := st.leaf.entry
  have dest : (p.stage k).leaf.base = callTarget base 1 :=
    grant.leaf.dest.trans (by
      unfold callTarget
      rw [if_neg ((show ∀ j : Fin 3, writerCallIndex j ≠ 0 from by decide) k), if_neg (by decide)])
  have pc := e.pc
  rw [dest] at pc
  have link := e.link
  rw [grant.leaf.resume] at link
  have idx := indexAt base k
  obtain ⟨t,ran,_⟩ := Quic.Vput.RISCV64.expectedRun _ e
  have clear := writerClear (p := p) (p.stage k).leaf (by rw [dest];exact away.2.2)
  have notLocal : ¬ (callTarget base 1-base).toNat < 368 := by
    change ¬ (base-0x4880#64-base).toNat < 368
    bv_omega
  have notWidth : callTarget base 1 ≠ callTarget base 0 := by
    change base-0x4880#64 ≠ base-0x48b0#64
    bv_omega
  refine .next ?_ ?_ (.done _)
  · rw [pc]
    intro eq
    have h := away.2.2
    rw [← Option.some.inj eq,BitVec.sub_self] at h
    contradiction
  · simp only [advance,pc,link,Option.getD_some,notLocal,notWidth,if_false,if_true,idx,writerReturn]
    unfold Quic.Vput.RISCV64.final at ran ⊢
    rw [ran]
    simp [clear]

end Quic.TPInt.RISCV64
