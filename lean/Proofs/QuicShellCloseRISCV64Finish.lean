import Proofs.QuicShellCloseRISCV64Setup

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


def written (c : Layout) (p : Key) (t : RAMMachine) (off d : Nat) (v : Word) :=
  put (patchWord (stage p t off 4) (c.physical d) v) .PC (plus p.entry (off+4))

theorem writtenOther (c : Layout) (p : Key) (t : RAMMachine) (off d : Nat) (v : Word)
    (reg : Register) (pc : reg ≠ .PC) (np : reg ≠ .nextPC) :
    (written c p t off d v).regs.get? reg = t.regs.get? reg := by
  rw [written,read_put_other _ _ _ _ pc,wordRegs,stage,read_put_other _ _ _ _ np]

theorem writtenAt {off d : Nat} {v : Word}
    (e : Loaded c l p s) (f : At c p s t n 13 off) (small : n ≤ 4)
    (dest : d = 8 ∨ ∃ i < n, d = 24 + 40 * i) :
    At c p s (written c p t off d v) n 13 (off+4) := by
  have stored := Saved.output e (f.toSaved.nextPC p off 4) small d dest v
  exact ⟨stored.putReg .PC _ (by decide),read_put _ _ _,
    (writtenOther _ _ _ _ _ _ .x2 (by decide) (by decide)).trans f.sp⟩

theorem finish (e : Loaded c l p s) (w : Resources) (small : w.sockets.length ≤ 4) :
    (model c).Finish p w s (LoopState c p s w.sockets.length) := by
  constructor
  intro u f
  change RAMMachine at u
  have a : At c p s u w.sockets.length 13 68 := f.toAt
  have d68 : DecodedAt c p u 68 4 (.STORE (8,r 0,r 9,8)) :=
    full (by decide) (by decide) (decode68 _ (noLanding e a.stable))
  have o68 : observe p u = some ⟨plus p.entry 68,4,[(.write,p.ctx+8,8)]⟩ := by
    simp only [observe,a.pc,Bind.bind,Option.bind,offsetAt _ 68 (by decide),f.ctx]
    rfl
  let v := written c p u 68 8 0
  have b : At c p s v w.sockets.length 13 72 :=
    writtenAt (v := 0) e a small (.inl rfl)
  have clear := storeCount e (a.toSaved.nextPC p 68 4).stable
    ((read_put_other _ .nextPC .x9 _ (by decide)).trans f.ctx)
  have npc : (patchWord (stage p u 68 4) (c.physical 8) 0).regs.get? .nextPC =
      some (plus p.entry 72) := by rw [wordRegs];exact read_put _ _ _
  have run := retireAt e a.stable a.pc (by decide) d68 clear npc
  have d72 : DecodedAt c p v 72 2 (.C_LI (0,r 10)) :=
    .compressed _ (by decide) (Quic.ShellInit.RISCV64.decode48 _ (zca e b.stable))
  have o72 : observe p v = some ⟨plus p.entry 72,2,[]⟩ := by
    simp only [observe,b.pc,Bind.bind,Option.bind,offsetAt _ 72 (by decide)]
    rfl
  have effect : (executeSite (.C_LI (0,r 10))).run (stage p v 72 2) =
      .ok (.Retire_Success ()) (put (stage p v 72 2) .x10 0) :=
    add_immediate 0 (r 0) (r 10) 0 rfl rfl
  obtain ⟨set,ready⟩ := regStep e b (by decide) (by decide) d72 .x10 0
    (by decide) (by decide) (by decide) effect o72
  obtain ⟨z,ret,done,back,abi,status,mem⟩ := epilogue e ready
    (updateHit _ _ _ _ _ _ (by decide))
  have same : z.mem = (patchWord u (c.physical 8) 0).mem := mem
  have atZ (off : Nat) : word z (c.physical off) =
      word (patchWord u (c.physical 8) 0) (c.physical off) :=
    wordCongr (fun _ _ => by rw [same])
  have k := wordsKeep e u 0 (i := w.sockets.length) (j := 8) small (.inl rfl)
  refine ⟨z,cpuStep e (by decide) a.pc (by decide) o68 run (set.append ret),
    back,abi,⟨done.stable.resident,done.frame⟩,status,?_,?_⟩
  · exact congrArg some ((atZ 8).trans (wordWrite _ _ _))
  · exact ⟨(congrArg some (atZ 0)).trans k.header,
      fun i hi => (congrArg some (atZ (16 + 40 * i))).trans (k.descriptor i hi),
      fun i hi => (congrArg some (atZ (24 + 40 * i))).trans (k.earlier i hi)⟩

end Quic.ShellClose.RISCV64
