import Proofs.QuicShellCloseRISCV64Epilogue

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


structure LoopState (c : Layout) (p : Key) (s : RAMMachine) (total i n : Nat) (t : RAMMachine) : Prop
    extends At c p s t total 13 (if n = 0 then 68 else 42) where
  ctx : t.regs.get? .x9 = some p.ctx
  count : t.regs.get? .x18 = some (BitVec.ofNat 64 n)
  cursor : t.regs.get? .x19 = some (p.slot i)

def update (p : Key) (t : RAMMachine) (off width : Nat) (reg : Register)
    (val : RegisterType reg) :=
  put (put (stage p t off width) reg val) .PC (plus p.entry (off+width))

theorem updateHit (p : Key) (t : RAMMachine) (off width : Nat) (reg : Register)
    (v : RegisterType reg) (h : reg ≠ .PC) :
    (update p t off width reg v).regs.get? reg = some v :=
  (read_put_other _ _ _ _ h).trans (read_put _ _ _)

theorem updateOther (p : Key) (t : RAMMachine) (off width : Nat) (reg q : Register)
    (v : RegisterType reg) (h : q ≠ .PC) (h' : q ≠ reg) (h'' : q ≠ .nextPC) :
    (update p t off width reg v).regs.get? q = t.regs.get? q :=
  (read_put_other _ _ _ _ h).trans
    ((read_put_other _ _ _ _ h').trans (read_put_other _ _ _ _ h''))

theorem regStep {off width : Nat} {inst : instruction} {ev : Event}
    (e : Loaded c l p s) (f : At c p s t n 13 off)
    (site : off ∈ offsets) (away : off ≠ 50)
    (dec : DecodedAt c p t off width inst)
    (reg : Register) (value : RegisterType reg) (allow : reg ∈ mutableRegs)
    (nn : .nextPC ≠ reg) (ns : .x2 ≠ reg)
    (effect : (executeSite inst).run (stage p t off width) =
      .ok (.Retire_Success ()) (put (stage p t off width) reg value))
    (obs : observe p t = some ev) :
    Segment (engine p) p.ret t [.cpu ev] (update p t off width reg value) ∧
    At c p s (update p t off width reg value) n 13 (off+width) := by
  have next := (read_put_other (stage p t off width) reg .nextPC value nn).trans
    (read_put t .nextPC (plus p.entry (off+width)))
  have retired := retireAt e f.stable f.pc site dec effect next
  have fv := (f.toSaved.nextPC p off width).putReg reg value allow
  refine ⟨cpuStep e site f.pc away obs retired (.nil _),
    ⟨fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩⟩
  exact (updateOther p t off width reg .x2 value (by decide) ns (by decide)).trans f.sp

theorem full {off : Nat} {inst : instruction}
    (fit : off+4 ≤ bytes.length) (enc : isRVC (halfword off) = false)
    (dec : (encdec_backwards (halfword (off+2) ++ halfword off)).run t = .ok inst t) :
    DecodedAt c p t off 4 inst :=
  .full _ enc (by rw [highHalf,if_pos fit];exact dec)

theorem countZero {n : Nat} (small : n ≤ 4) : (BitVec.ofNat 64 n = 0#64) ↔ n = 0 := by
  constructor
  · intro h
    have v := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at v
    omega
  · intro h;subst n;rfl


theorem test38 {i left : Nat} (e : Loaded c l p s) (f : At c p s t n 13 38)
    (small : left ≤ 4)
    (ctx : t.regs.get? .x9 = some p.ctx)
    (count : t.regs.get? .x18 = some (BitVec.ofNat 64 left))
    (ptr : t.regs.get? .x19 = some (p.slot i)) :
    ∃ u, Segment (engine p) p.ret t [cpu .linuxRV p i 38 4 .none] u ∧
      LoopState c p s n i left u ∧ u.mem = t.mem := by
  let a := stage p t 38 4
  have fa := f.toSaved.nextPC p 38 4
  have pc : a.regs.get? .PC = some (plus p.entry 38) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have d : DecodedAt c p t 38 4 (.BTYPE (30,r 0,r 18,.BEQ)) :=
    full (by decide) (by decide) (decode38 _ (noLanding e f.stable))
  have obs : observe p t = some ⟨plus p.entry 38,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 38 (by decide)]
    rfl
  have target : plus p.entry 38 + sign_extend (m := 64) (30 : BitVec 13) = plus p.entry 68 := by
    change plus p.entry 38 + (30 : Word) = plus p.entry 68
    unfold plus;bv_omega
  have effect := branchBEQ a _ (30 : BitVec 13) _ pc
    ((read_put_other _ .nextPC .x18 _ (by decide)).trans count)
    (by rw [target];exact e.alignedCode 68 (by decide)) (zca e fa.stable)
  rw [target] at effect
  by_cases zero : left = 0
  · have test := (countZero small).mpr zero
    rw [if_pos test] at effect
    have state : Saved c s (put a .nextPC (plus p.entry 68)) n 13 :=
      fa.putReg .nextPC _ (by decide)
    have path := retireAt e f.stable f.pc (by decide) d effect (read_put _ _ _)
    refine ⟨_,cpuStep e (by decide) f.pc (by decide) obs path (.nil _),
      ⟨⟨state.putReg .PC _ (by decide),?_,?_⟩,?_,?_,?_⟩,rfl⟩
    · rw [if_pos zero]; exact read_put _ _ _
    all_goals simp (disch := decide) only [a,stage,read_put_other,f.sp,ctx,count,ptr]
  · have test := mt (countZero small).mp zero
    rw [if_neg test] at effect
    have state : Saved c s (a) n 13 :=
      fa
    have path := retireAt e f.stable f.pc (by decide) d effect (read_put _ _ _)
    refine ⟨_,cpuStep e (by decide) f.pc (by decide) obs path (.nil _),
      ⟨⟨state.putReg .PC _ (by decide),?_,?_⟩,?_,?_,?_⟩,rfl⟩
    · rw [if_neg zero]; exact read_put _ _ _
    all_goals simp (disch := decide) only [a,stage,read_put_other,f.sp,ctx,count,ptr]

theorem test64 {i left : Nat} (e : Loaded c l p s) (f : At c p s t n 13 64)
    (small : left ≤ 4)
    (ctx : t.regs.get? .x9 = some p.ctx)
    (count : t.regs.get? .x18 = some (BitVec.ofNat 64 left))
    (ptr : t.regs.get? .x19 = some (p.slot i)) :
    ∃ u, Segment (engine p) p.ret t [cpu .linuxRV p i 64 4 .none] u ∧
      LoopState c p s n i left u ∧ u.mem = t.mem := by
  let a := stage p t 64 4
  have fa := f.toSaved.nextPC p 64 4
  have pc : a.regs.get? .PC = some (plus p.entry 64) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have d : DecodedAt c p t 64 4 (.BTYPE (-22,r 0,r 18,.BNE)) :=
    full (by decide) (by decide) (decode64 _ (noLanding e f.stable))
  have obs : observe p t = some ⟨plus p.entry 64,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 64 (by decide)]
    rfl
  have target : plus p.entry 64 + sign_extend (m := 64) (-22 : BitVec 13) = plus p.entry 42 := by
    change plus p.entry 64 + (-22 : Word) = plus p.entry 42
    unfold plus;bv_omega
  have effect := branchBNE a _ (-22 : BitVec 13) _ pc
    ((read_put_other _ .nextPC .x18 _ (by decide)).trans count)
    (by rw [target];exact e.alignedCode 42 (by decide)) (zca e fa.stable)
  rw [target] at effect
  by_cases zero : left = 0
  · have test := (countZero small).mpr zero
    rw [if_neg (fun h => h test)] at effect
    have state : Saved c s (a) n 13 :=
      fa
    have path := retireAt e f.stable f.pc (by decide) d effect (read_put _ _ _)
    refine ⟨_,cpuStep e (by decide) f.pc (by decide) obs path (.nil _),
      ⟨⟨state.putReg .PC _ (by decide),?_,?_⟩,?_,?_,?_⟩,rfl⟩
    · rw [if_pos zero]; exact read_put _ _ _
    all_goals simp (disch := decide) only [a,stage,read_put_other,f.sp,ctx,count,ptr]
  · have test := mt (countZero small).mp zero
    rw [if_pos test] at effect
    have state : Saved c s (put a .nextPC (plus p.entry 42)) n 13 :=
      fa.putReg .nextPC _ (by decide)
    have path := retireAt e f.stable f.pc (by decide) d effect (read_put _ _ _)
    refine ⟨_,cpuStep e (by decide) f.pc (by decide) obs path (.nil _),
      ⟨⟨state.putReg .PC _ (by decide),?_,?_⟩,?_,?_,?_⟩,rfl⟩
    · rw [if_neg zero]; exact read_put _ _ _
    all_goals simp (disch := decide) only [a,stage,read_put_other,f.sp,ctx,count,ptr]

end Quic.ShellClose.RISCV64
