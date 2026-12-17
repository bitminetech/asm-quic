import Proofs.QuicShellCloseRISCV64Finish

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


structure Point (c : Layout) (p : Key) (s t : RAMMachine) (n i left off : Nat) : Prop
    extends At c p s t n 13 off where
  ctx : t.regs.get? .x9 = some p.ctx
  count : t.regs.get? .x18 = some (BitVec.ofNat 64 (left+1))
  cursor : t.regs.get? .x19 = some (p.slot i)

variable {i left : Nat} {fd : Word}

theorem prepare (e : Loaded c l p s) (f : LoopState c p s n i (left+1) t)
    (bound : i < 4) (input : word t (c.physical (16 + 40 * i)) = fd) :
    ∃ u, Segment (engine p) p.ret t
      [cpu .linuxRV p i 42 4 (.slot .read 0 8),cpu .linuxRV p i 46 4 .none] u ∧
      Point c p s u n i left 50 ∧ u.regs.get? .x10 = some fd ∧
      u.regs.get? .x17 = some 57 ∧ u.mem = t.mem := by
  have a : At c p s t n 13 42 := f.toAt
  have d42 : DecodedAt c p t 42 4 (.LOAD (0,r 19,r 10,false,8)) :=
    full (by decide) (by decide) (decode42 _ (noLanding e a.stable))
  have o42 : observe p t = some ⟨plus p.entry 42,4,[(.read,p.slot i,8)]⟩ := by
    simp only [observe,a.pc,Bind.bind,Option.bind,offsetAt _ 42 (by decide),f.cursor]
    rfl
  have h := loadFD e (a.toSaved.nextPC p 42 4).stable i bound
    ((read_put_other _ .nextPC .x19 _ (by decide)).trans f.cursor)
  have val : word (stage p t 42 4) (c.physical (16 + 40 * i)) = fd := input
  rw [val] at h
  obtain ⟨first,b⟩ := regStep e a (by decide) (by decide) d42 .x10 fd
    (by decide) (by decide) (by decide) h o42
  let v := update p t 42 4 .x10 fd
  have d46 : DecodedAt c p v 46 4 (.ITYPE (57,r 0,r 17,.ADDI)) :=
    full (by decide) (by decide) (decode46 _ (noLanding e b.stable))
  have o46 : observe p v = some ⟨plus p.entry 46,4,[]⟩ := by
    have pc : v.regs.get? .PC = some (plus p.entry 46) := b.pc
    simp only [observe,pc,Bind.bind,Option.bind,offsetAt _ 46 (by decide)]
    rfl
  obtain ⟨second,out⟩ := regStep (off := 46) e b (by decide) (by decide) d46 .x17 (57#64)
    (by decide) (by decide) (by decide) (setNumber _) o46
  refine ⟨_,first.append second,⟨out,?_,?_,?_⟩,?_,?_,rfl⟩
  all_goals simp (disch := decide) only [update,stage,read_put_other,read_put,
    f.cursor,f.ctx,f.count]
  all_goals rfl

theorem Point.resumeAt (f : Point c p s t n i left 50) (v : Word) :
    Point c p s (resume p t v) n i left 54 ∧ (resume p t v).regs.get? .x10 = some v := by
  have ok := ((f.toSaved.putReg .x10 v (by decide)).putReg .nextPC
    (plus p.entry 54) (by decide)).putReg .PC (plus p.entry 54) (by decide)
  obtain ⟨pc,result,_,same⟩ := resumeFacts p t v
  exact ⟨⟨⟨ok,pc,(same _ (by decide)).trans f.sp⟩,(same _ (by decide)).trans f.ctx,
    (same _ (by decide)).trans f.count,(same _ (by decide)).trans f.cursor⟩,result⟩

theorem recordCode {v : Word} (e : Loaded c l p s) (f : Point c p s t n i left 54)
    (bound : i < n) (small : n ≤ 4) (code : t.regs.get? .x10 = some v) :
    ∃ u, Segment (engine p) p.ret t [cpu .linuxRV p i 54 4 (.slot .write 8 8)] u ∧
      Point c p s u n i left 58 ∧ u.mem = (patchWord t (c.physical (24 + 40 * i)) v).mem := by
  have d54 : DecodedAt c p t 54 4 (.STORE (8,r 10,r 19,8)) :=
    full (by decide) (by decide) (decode54 _ (noLanding e f.stable))
  have o54 : observe p t = some ⟨plus p.entry 54,4,[(.write,plus p.ctx (16 + 40 * i + 8),8)]⟩ := by
    have eq : p.slot i + 8 = plus p.ctx (16 + 40 * i + 8) := advancePC _ _ _
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 54 (by decide),f.cursor]
    rw [← eq];rfl
  let d := 24 + 40 * i
  have effect := storeReport e (f.toSaved.nextPC p 54 4).stable i (by omega)
    ((read_put_other _ .nextPC .x19 _ (by decide)).trans f.cursor) v
    ((read_put_other _ .nextPC .x10 _ (by decide)).trans code)
  have npc : (patchWord (stage p t 54 4) (c.physical d) v).regs.get? .nextPC =
      some (plus p.entry 58) := by rw [wordRegs];exact read_put _ _ _
  have h := retireAt e f.stable f.pc (by decide) d54 effect npc
  refine ⟨written c p t 54 d v,cpuStep e (by decide) f.pc (by decide) o54 h (.nil _),
    ⟨writtenAt e f.toAt small (.inr ⟨i,bound,rfl⟩),?_,?_,?_⟩,rfl⟩
  all_goals simp (disch := decide) only [writtenOther,f.ctx,f.count,f.cursor]

theorem advanceSlot (e : Loaded c l p s) (f : Point c p s t n i left 58)
    (small : left ≤ 4) :
    ∃ u, Segment (engine p) p.ret t
      [cpu .linuxRV p i 58 4 .none,cpu .linuxRV p i 62 2 .none,cpu .linuxRV p i 64 4 .none] u ∧
      LoopState c p s n (i+1) left u ∧ u.mem = t.mem := by
  have d58 : DecodedAt c p t 58 4 (.ITYPE (40,r 19,r 19,.ADDI)) :=
    full (by decide) (by decide) (decode58 _ (noLanding e f.stable))
  have o58 : observe p t = some ⟨plus p.entry 58,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 58 (by decide)]
    rfl
  have h := bump (stage p t 58 4) _
    ((read_put_other _ .nextPC .x19 _ (by decide)).trans f.cursor)
  have incr : p.slot i + 40 = p.slot (i+1) := by
    change plus p.ctx (16 + 40 * i) + BitVec.ofNat 64 40 = _
    rw [advancePC,show 16 + 40 * i+40 = 16 + 40 * (i+1) by omega];rfl
  rw [incr] at h
  obtain ⟨first,a⟩ := regStep e f.toAt (by decide) (by decide) d58 .x19 (p.slot (i+1))
    (by decide) (by decide) (by decide) h o58
  let u := update p t 58 4 .x19 (p.slot (i+1))
  have d62 : DecodedAt c p u 62 2 (.C_ADDI (-1,r 18)) :=
    .compressed _ (by decide) (decode62 _ (zca e a.stable))
  have o62 : observe p u = some ⟨plus p.entry 62,2,[]⟩ := by
    have pc : u.regs.get? .PC = some (plus p.entry 62) := a.pc
    simp only [observe,pc,Bind.bind,Option.bind,offsetAt _ 62 (by decide)]
    rfl
  have dec := decrement (stage p u 62 2) _
    ((read_put_other _ .nextPC .x18 _ (by decide)).trans
      ((updateOther p t 58 4 .x19 .x18 _ (by decide) (by decide) (by decide)).trans f.count))
  rw [BitVec.ofNat_add,show BitVec.ofNat 64 1 = 1 from rfl,BitVec.add_sub_cancel] at dec
  obtain ⟨second,b⟩ := regStep (off := 62) e a (by decide) (by decide) d62 .x18
    (BitVec.ofNat 64 left) (by decide) (by decide) (by decide) dec o62
  let v := update p u 62 2 .x18 (BitVec.ofNat 64 left)
  have ctx : v.regs.get? .x9 = some p.ctx := by
    simp (disch := decide) only [v,u,update,stage,read_put_other,f.ctx]
  have ptr : v.regs.get? .x19 = some (p.slot (i+1)) := by
    simp (disch := decide) only [v,u,update,stage,read_put_other,read_put]
  obtain ⟨z,tail,ready,mem⟩ := test64 e b small ctx (updateHit _ _ _ _ _ _ (by decide)) ptr
  exact ⟨z,first.append (second.append tail),ready,mem⟩

end Quic.ShellClose.RISCV64
