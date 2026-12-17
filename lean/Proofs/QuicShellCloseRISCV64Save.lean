import Proofs.QuicShellCloseRISCV64Stack

noncomputable section
namespace Quic.ShellClose.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}

theorem known0 (e : Loaded c l p s) :
    s.regs.get? .x1 = some (spill s 0) := by
  obtain ⟨v,hv⟩ := e.defined .x1 (by decide)
  change s.regs.get? .x1 = some ((s.regs.get? .x1).getD 0)
  rw [hv]; rfl

theorem known1 (e : Loaded c l p s) :
    s.regs.get? .x8 = some (spill s 1) := by
  obtain ⟨v,hv⟩ := e.defined .x8 (by decide)
  change s.regs.get? .x8 = some ((s.regs.get? .x8).getD 0)
  rw [hv]; rfl

theorem known2 (e : Loaded c l p s) :
    s.regs.get? .x9 = some (spill s 2) := by
  obtain ⟨v,hv⟩ := e.defined .x9 (by decide)
  change s.regs.get? .x9 = some ((s.regs.get? .x9).getD 0)
  rw [hv]; rfl

theorem known3 (e : Loaded c l p s) :
    s.regs.get? .x18 = some (spill s 3) := by
  obtain ⟨v,hv⟩ := e.defined .x18 (by decide)
  change s.regs.get? .x18 = some ((s.regs.get? .x18).getD 0)
  rw [hv]; rfl

theorem known4 (e : Loaded c l p s) :
    s.regs.get? .x19 = some (spill s 4) := by
  obtain ⟨v,hv⟩ := e.defined .x19 (by decide)
  change s.regs.get? .x19 = some ((s.regs.get? .x19).getD 0)
  rw [hv]; rfl

theorem known5 (e : Loaded c l p s) :
    s.regs.get? .x20 = some (spill s 5) := by
  obtain ⟨v,hv⟩ := e.defined .x20 (by decide)
  change s.regs.get? .x20 = some ((s.regs.get? .x20).getD 0)
  rw [hv]; rfl

theorem known6 (e : Loaded c l p s) :
    s.regs.get? .x21 = some (spill s 6) := by
  obtain ⟨v,hv⟩ := e.defined .x21 (by decide)
  change s.regs.get? .x21 = some ((s.regs.get? .x21).getD 0)
  rw [hv]; rfl

theorem known7 (e : Loaded c l p s) :
    s.regs.get? .x22 = some (spill s 7) := by
  obtain ⟨v,hv⟩ := e.defined .x22 (by decide)
  change s.regs.get? .x22 = some ((s.regs.get? .x22).getD 0)
  rw [hv]; rfl

theorem known8 (e : Loaded c l p s) :
    s.regs.get? .x23 = some (spill s 8) := by
  obtain ⟨v,hv⟩ := e.defined .x23 (by decide)
  change s.regs.get? .x23 = some ((s.regs.get? .x23).getD 0)
  rw [hv]; rfl

theorem known9 (e : Loaded c l p s) :
    s.regs.get? .x24 = some (spill s 9) := by
  obtain ⟨v,hv⟩ := e.defined .x24 (by decide)
  change s.regs.get? .x24 = some ((s.regs.get? .x24).getD 0)
  rw [hv]; rfl

theorem known10 (e : Loaded c l p s) :
    s.regs.get? .x25 = some (spill s 10) := by
  obtain ⟨v,hv⟩ := e.defined .x25 (by decide)
  change s.regs.get? .x25 = some ((s.regs.get? .x25).getD 0)
  rw [hv]; rfl

theorem known11 (e : Loaded c l p s) :
    s.regs.get? .x26 = some (spill s 11) := by
  obtain ⟨v,hv⟩ := e.defined .x26 (by decide)
  change s.regs.get? .x26 = some ((s.regs.get? .x26).getD 0)
  rw [hv]; rfl

theorem known12 (e : Loaded c l p s) :
    s.regs.get? .x27 = some (spill s 12) := by
  obtain ⟨v,hv⟩ := e.defined .x27 (by decide)
  change s.regs.get? .x27 = some ((s.regs.get? .x27).getD 0)
  rw [hv]; rfl


def preTrace (p : Key) : List Action :=
  [cpu .linuxRV p 0 0 2 .none,saveEvent p 0,saveEvent p 1,saveEvent p 2,saveEvent p 3,saveEvent p 4,saveEvent p 5,saveEvent p 6,saveEvent p 7,saveEvent p 8,saveEvent p 9,saveEvent p 10,saveEvent p 11,saveEvent p 12]

theorem prologue (e : Loaded c l p s) (n : Nat) :
    ∃ t, Segment (engine p) p.ret s (preTrace p) t ∧ Saving c p s t n 13 := by
  obtain ⟨s0,t0,f0⟩ := allocate e n
  have src0 : (rX_bits (r 1)).run (stage p s0 2 2) =
      .ok (spill s 0) (stage p s0 2 2) :=
    Quic.ShellInit.RISCV64.read1 _ _
      ((read_put_other _ .nextPC .x1 _ (by decide)).trans
        ((f0.regs .x1 (by decide)).trans (known0 e)))
  obtain ⟨t1,f1⟩ := saveTrace (k := 0) e f0 (by decide) (by decide)
    (r 1) 0 (.C_SDSP (0,r 1))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode2 _ (zca e f0.stable))) rfl rfl src0
  let s1 := saveStep c p s s0 0
  have src1 : (rX_bits (r 8)).run (stage p s1 4 2) =
      .ok (spill s 1) (stage p s1 4 2) :=
    Quic.ShellInit.RISCV64.read8 _ _
      ((read_put_other _ .nextPC .x8 _ (by decide)).trans
        ((f1.regs .x8 (by decide)).trans (known1 e)))
  obtain ⟨t2,f2⟩ := saveTrace (k := 1) e f1 (by decide) (by decide)
    (r 8) 8 (.C_SDSP (1,r 8))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode4 _ (zca e f1.stable))) rfl rfl src1
  let s2 := saveStep c p s s1 1
  have src2 : (rX_bits (r 9)).run (stage p s2 6 2) =
      .ok (spill s 2) (stage p s2 6 2) :=
    Quic.ShellInit.RISCV64.read9 _ _
      ((read_put_other _ .nextPC .x9 _ (by decide)).trans
        ((f2.regs .x9 (by decide)).trans (known2 e)))
  obtain ⟨t3,f3⟩ := saveTrace (k := 2) e f2 (by decide) (by decide)
    (r 9) 16 (.C_SDSP (2,r 9))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode6 _ (zca e f2.stable))) rfl rfl src2
  let s3 := saveStep c p s s2 2
  have src3 : (rX_bits (r 18)).run (stage p s3 8 2) =
      .ok (spill s 3) (stage p s3 8 2) :=
    Quic.ShellInit.RISCV64.read18 _ _
      ((read_put_other _ .nextPC .x18 _ (by decide)).trans
        ((f3.regs .x18 (by decide)).trans (known3 e)))
  obtain ⟨t4,f4⟩ := saveTrace (k := 3) e f3 (by decide) (by decide)
    (r 18) 24 (.C_SDSP (3,r 18))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode8 _ (zca e f3.stable))) rfl rfl src3
  let s4 := saveStep c p s s3 3
  have src4 : (rX_bits (r 19)).run (stage p s4 10 2) =
      .ok (spill s 4) (stage p s4 10 2) :=
    Quic.ShellInit.RISCV64.read19 _ _
      ((read_put_other _ .nextPC .x19 _ (by decide)).trans
        ((f4.regs .x19 (by decide)).trans (known4 e)))
  obtain ⟨t5,f5⟩ := saveTrace (k := 4) e f4 (by decide) (by decide)
    (r 19) 32 (.C_SDSP (4,r 19))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode10 _ (zca e f4.stable))) rfl rfl src4
  let s5 := saveStep c p s s4 4
  have src5 : (rX_bits (r 20)).run (stage p s5 12 2) =
      .ok (spill s 5) (stage p s5 12 2) :=
    Quic.ShellInit.RISCV64.read20 _ _
      ((read_put_other _ .nextPC .x20 _ (by decide)).trans
        ((f5.regs .x20 (by decide)).trans (known5 e)))
  obtain ⟨t6,f6⟩ := saveTrace (k := 5) e f5 (by decide) (by decide)
    (r 20) 40 (.C_SDSP (5,r 20))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode12 _ (zca e f5.stable))) rfl rfl src5
  let s6 := saveStep c p s s5 5
  have src6 : (rX_bits (r 21)).run (stage p s6 14 2) =
      .ok (spill s 6) (stage p s6 14 2) :=
    Quic.ShellInit.RISCV64.read21 _ _
      ((read_put_other _ .nextPC .x21 _ (by decide)).trans
        ((f6.regs .x21 (by decide)).trans (known6 e)))
  obtain ⟨t7,f7⟩ := saveTrace (k := 6) e f6 (by decide) (by decide)
    (r 21) 48 (.C_SDSP (6,r 21))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode14 _ (zca e f6.stable))) rfl rfl src6
  let s7 := saveStep c p s s6 6
  have src7 : (rX_bits (r 22)).run (stage p s7 16 2) =
      .ok (spill s 7) (stage p s7 16 2) :=
    Quic.ShellInit.RISCV64.read22 _ _
      ((read_put_other _ .nextPC .x22 _ (by decide)).trans
        ((f7.regs .x22 (by decide)).trans (known7 e)))
  obtain ⟨t8,f8⟩ := saveTrace (k := 7) e f7 (by decide) (by decide)
    (r 22) 56 (.C_SDSP (7,r 22))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode16 _ (zca e f7.stable))) rfl rfl src7
  let s8 := saveStep c p s s7 7
  have src8 : (rX_bits (r 23)).run (stage p s8 18 2) =
      .ok (spill s 8) (stage p s8 18 2) :=
    Quic.ShellInit.RISCV64.read23 _ _
      ((read_put_other _ .nextPC .x23 _ (by decide)).trans
        ((f8.regs .x23 (by decide)).trans (known8 e)))
  obtain ⟨t9,f9⟩ := saveTrace (k := 8) e f8 (by decide) (by decide)
    (r 23) 64 (.C_SDSP (8,r 23))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode18 _ (zca e f8.stable))) rfl rfl src8
  let s9 := saveStep c p s s8 8
  have src9 : (rX_bits (r 24)).run (stage p s9 20 2) =
      .ok (spill s 9) (stage p s9 20 2) :=
    Quic.ShellInit.RISCV64.read24 _ _
      ((read_put_other _ .nextPC .x24 _ (by decide)).trans
        ((f9.regs .x24 (by decide)).trans (known9 e)))
  obtain ⟨t10,f10⟩ := saveTrace (k := 9) e f9 (by decide) (by decide)
    (r 24) 72 (.C_SDSP (9,r 24))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode20 _ (zca e f9.stable))) rfl rfl src9
  let s10 := saveStep c p s s9 9
  have src10 : (rX_bits (r 25)).run (stage p s10 22 2) =
      .ok (spill s 10) (stage p s10 22 2) :=
    Quic.ShellInit.RISCV64.read25 _ _
      ((read_put_other _ .nextPC .x25 _ (by decide)).trans
        ((f10.regs .x25 (by decide)).trans (known10 e)))
  obtain ⟨t11,f11⟩ := saveTrace (k := 10) e f10 (by decide) (by decide)
    (r 25) 80 (.C_SDSP (10,r 25))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode22 _ (zca e f10.stable))) rfl rfl src10
  let s11 := saveStep c p s s10 10
  have src11 : (rX_bits (r 26)).run (stage p s11 24 2) =
      .ok (spill s 11) (stage p s11 24 2) :=
    Quic.ShellInit.RISCV64.read26 _ _
      ((read_put_other _ .nextPC .x26 _ (by decide)).trans
        ((f11.regs .x26 (by decide)).trans (known11 e)))
  obtain ⟨t12,f12⟩ := saveTrace (k := 11) e f11 (by decide) (by decide)
    (r 26) 88 (.C_SDSP (11,r 26))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode24 _ (zca e f11.stable))) rfl rfl src11
  let s12 := saveStep c p s s11 11
  have src12 : (rX_bits (r 27)).run (stage p s12 26 2) =
      .ok (spill s 12) (stage p s12 26 2) :=
    Quic.ShellInit.RISCV64.read27 _ _
      ((read_put_other _ .nextPC .x27 _ (by decide)).trans
        ((f12.regs .x27 (by decide)).trans (known12 e)))
  obtain ⟨t13,f13⟩ := saveTrace (k := 12) e f12 (by decide) (by decide)
    (r 27) 96 (.C_SDSP (12,r 27))
    (.compressed _ (by decide) (Quic.ShellInit.RISCV64.decode26 _ (zca e f12.stable))) rfl rfl src12
  let s13 := saveStep c p s s12 12
  exact ⟨s13,t0.append (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append (t9.append (t10.append (t11.append (t12.append (t13))))))))))))),f13⟩

theorem Saving.word (e : Loaded c l p s) (h : Saving c p s t n k)
    {off : Nat} (ok : AlignedWord off) :
    RISCV64.word t (c.physical off) = RISCV64.word s (c.physical off) := by
  apply wordCongr
  intro i hi
  exact h.outside _ ((e.context off ok).2 _ (inCell e ok i hi))

theorem Saving.keeps (e : Loaded c l p s) (h : Saving c p s t n k) : (model c).Keeps p 0 s t := by
  refine ⟨congrArg some (Saving.word e h (off := 0) (by unfold AlignedWord;decide)),?_,?_⟩
  · intro i hi
    exact congrArg some (Saving.word e h (off := 16 + 40 * i) (by unfold AlignedWord;omega))
  · intro i hi; omega

end Quic.ShellClose.RISCV64
