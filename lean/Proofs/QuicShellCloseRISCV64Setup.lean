import Proofs.QuicShellCloseRISCV64Steps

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


theorem setup (e : Loaded c l p s) (n : Nat) (small : n ≤ 4)
    (count : word s (c.physical 8) = BitVec.ofNat 64 n) :
    ∃ t, Segment (engine p) p.ret s (headPlan p .linuxRV) t ∧
      LoopState c p s n 0 n t ∧ (model c).Keeps p 0 s t := by
  obtain ⟨u,pre,save⟩ := prologue e n
  have pc28 : u.regs.get? .PC = some (plus p.entry 28) := save.pc
  have ctx : u.regs.get? .x10 = some p.ctx := (save.regs _ (by decide)).trans e.ctx
  have d28 : DecodedAt c p u 28 2 (.C_MV (r 9,r 10)) :=
    .compressed _ (by decide) (decode28 _ (zca e save.stable))
  have o28 : observe p u = some ⟨plus p.entry 28,2,[]⟩ := by
    simp only [observe,pc28,Bind.bind,Option.bind,offsetAt _ 28 (by decide)]
    rfl
  obtain ⟨a,f30⟩ := regStep (off := 28) e save.toAt (by decide) (by decide) d28
    .x9 p.ctx (by decide) (by decide) (by decide)
    (moveCtx _ _ ((read_put_other _ .nextPC .x10 _ (by decide)).trans ctx)) o28
  let v := update p u 28 2 .x9 p.ctx
  have x9 : v.regs.get? .x9 = some p.ctx := updateHit _ _ _ _ _ _ (by decide)
  have d30 : DecodedAt c p v 30 4 (.LOAD (8,r 9,r 18,false,8)) :=
    full (by decide) (by decide) (decode30 _ (noLanding e f30.stable))
  have o30 : observe p v = some ⟨plus p.entry 30,4,[(.read,p.ctx+8,8)]⟩ := by
    have pc : v.regs.get? .PC = some (plus p.entry 30) := f30.pc
    simp only [observe,pc,Bind.bind,Option.bind,offsetAt _ 30 (by decide),x9]
    rfl
  have value : word (stage p v 30 4) (c.physical 8) = BitVec.ofNat 64 n :=
    (Saving.word e save (off := 8) (by unfold AlignedWord;decide)).trans count
  have load := loadCount e (f30.toSaved.nextPC p 30 4).stable
    ((read_put_other _ .nextPC .x9 _ (by decide)).trans x9)
  rw [value] at load
  obtain ⟨b,f34⟩ := regStep (off := 30) e f30 (by decide) (by decide) d30
    .x18 (BitVec.ofNat 64 n) (by decide) (by decide) (by decide) load o30
  let w := update p v 30 4 .x18 (BitVec.ofNat 64 n)
  have base : w.regs.get? .x9 = some p.ctx :=
    (updateOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans x9
  have d34 : DecodedAt c p w 34 4 (.ITYPE (16,r 9,r 19,.ADDI)) :=
    full (by decide) (by decide) (decode34 _ (noLanding e f34.stable))
  have o34 : observe p w = some ⟨plus p.entry 34,4,[]⟩ := by
    have pc : w.regs.get? .PC = some (plus p.entry 34) := f34.pc
    simp only [observe,pc,Bind.bind,Option.bind,offsetAt _ 34 (by decide)]
    rfl
  obtain ⟨d,f38⟩ := regStep (off := 34) e f34 (by decide) (by decide) d34
    .x19 (p.ctx+16) (by decide) (by decide) (by decide)
    (cursor _ _ ((read_put_other _ .nextPC .x9 _ (by decide)).trans base)) o34
  let z := update p w 34 4 .x19 (p.ctx+16)
  have ptr : z.regs.get? .x19 = some (p.slot 0) := updateHit _ _ _ _ _ _ (by decide)
  have ctr : z.regs.get? .x18 = some (BitVec.ofNat 64 n) :=
    (updateOther p w 34 4 .x19 .x18 _ (by decide) (by decide) (by decide)).trans
      (updateHit p v 30 4 .x18 _ (by decide))
  obtain ⟨last,q,state,mem⟩ := test38 e f38 small
    ((updateOther p w 34 4 .x19 .x9 _ (by decide) (by decide) (by decide)).trans base) ctr ptr
  refine ⟨last,pre.append (a.append (b.append (d.append q))),state,?_⟩
  have keep := Saving.keeps e save
  have same : last.mem = u.mem := mem
  have transfer (i : Nat) : word last (c.physical i) = word u (c.physical i) :=
    wordCongr (fun _ _ => by rw [same])
  exact ⟨(congrArg some (transfer 0)).trans keep.header,
    fun j hj => (congrArg some (transfer (16+40*j))).trans (keep.descriptor j hj),
    fun j hj => by omega⟩

end Quic.ShellClose.RISCV64
