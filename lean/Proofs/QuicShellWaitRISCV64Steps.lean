import Proofs.QuicShellWaitRISCV64Epilogue
import Proofs.QuicShellWaitFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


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
    (e : Loaded c l p s) (f : At c p s t 13 off)
    (site : off ∈ offsets) (away : off ∉ traps .wait)
    (dec : DecodedAt c p t off width inst)
    (reg : Register) (value : RegisterType reg) (allow : reg ∈ mutableRegs)
    (nn : .nextPC ≠ reg) (ns : .x2 ≠ reg)
    (effect : (executeSite inst).run (stage p t off width) =
      .ok (.Retire_Success ()) (put (stage p t off width) reg value))
    (obs : observe .wait p t = some ev) :
    Segment (engine c p) p.ret t [.cpu ev] (update p t off width reg value) ∧
    At c p s (update p t off width reg value) 13 (off+width) := by
  have next := (read_put_other (stage p t off width) reg .nextPC value nn).trans
    (read_put t .nextPC (plus p.entry (off+width)))
  have retired := retireAt e f.stable f.pc site dec effect next
  have fv := (f.toSaved.nextPC off width).putReg reg value allow
  refine ⟨cpuStep e site f.pc away obs retired (.nil _),
    ⟨fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩⟩
  exact (updateOther p t off width reg .x2 value (by decide) ns (by decide)).trans f.sp

theorem full {off : Nat} {inst : instruction}
    (fit : off+4 ≤ bytes.length) (enc : isRVC (halfword off) = false)
    (dec : (encdec_backwards (halfword (off+2) ++ halfword off)).run t = .ok inst t) :
    DecodedAt c p t off 4 inst :=
  .full _ enc (by rw [highHalf,if_pos fit];exact dec)


private abbrev cr : BitVec 3 → cregidx := .Cregidx

theorem read7 (s : RAMMachine) (value : Address) (known : s.regs.get? .x7 = some value) :
    (rX_bits (r 7)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 value known]

theorem write7 (s : RAMMachine) (value : Address) :
    (wX_bits (r 7) value).run s = .ok () (put s .x7 value) := rfl

theorem read12 (s : RAMMachine) (value : Address) (known : s.regs.get? .x12 = some value) :
    (rX_bits (r 12)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 value known]

theorem write12 (s : RAMMachine) (value : Address) :
    (wX_bits (r 12) value).run s = .ok () (put s .x12 value) := rfl

theorem read13 (s : RAMMachine) (value : Address) (known : s.regs.get? .x13 = some value) :
    (rX_bits (r 13)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 value known]

theorem write13 (s : RAMMachine) (value : Address) :
    (wX_bits (r 13) value).run s = .ok () (put s .x13 value) := rfl

theorem read14 (s : RAMMachine) (value : Address) (known : s.regs.get? .x14 = some value) :
    (rX_bits (r 14)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 value known]

theorem write14 (s : RAMMachine) (value : Address) :
    (wX_bits (r 14) value).run s = .ok () (put s .x14 value) := rfl

theorem read17 (s : RAMMachine) (value : Address) (known : s.regs.get? .x17 = some value) :
    (rX_bits (r 17)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 value known]

theorem write17 (s : RAMMachine) (value : Address) :
    (wX_bits (r 17) value).run s = .ok () (put s .x17 value) := rfl

theorem read19 (s : RAMMachine) (value : Address) (known : s.regs.get? .x19 = some value) :
    (rX_bits (r 19)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x19 value known]

theorem write19 (s : RAMMachine) (value : Address) :
    (wX_bits (r 19) value).run s = .ok () (put s .x19 value) := rfl

theorem read20 (s : RAMMachine) (value : Address) (known : s.regs.get? .x20 = some value) :
    (rX_bits (r 20)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x20 value known]

theorem write20 (s : RAMMachine) (value : Address) :
    (wX_bits (r 20) value).run s = .ok () (put s .x20 value) := rfl

theorem read28 (s : RAMMachine) (value : Address) (known : s.regs.get? .x28 = some value) :
    (rX_bits (r 28)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 value known]

theorem write28 (s : RAMMachine) (value : Address) :
    (wX_bits (r 28) value).run s = .ok () (put s .x28 value) := rfl

theorem read29 (s : RAMMachine) (value : Address) (known : s.regs.get? .x29 = some value) :
    (rX_bits (r 29)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 value known]

theorem write29 (s : RAMMachine) (value : Address) :
    (wX_bits (r 29) value).run s = .ok () (put s .x29 value) := rfl

theorem read30 (s : RAMMachine) (value : Address) (known : s.regs.get? .x30 = some value) :
    (rX_bits (r 30)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x30 value known]

theorem write30 (s : RAMMachine) (value : Address) :
    (wX_bits (r 30) value).run s = .ok () (put s .x30 value) := rfl

theorem read31 (s : RAMMachine) (value : Address) (known : s.regs.get? .x31 = some value) :
    (rX_bits (r 31)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x31 value known]

theorem write31 (s : RAMMachine) (value : Address) :
    (wX_bits (r 31) value).run s = .ok () (put s .x31 value) := rfl

theorem decoded28 (e : Loaded c l p s) (f : At c p s t 13 28) :
    DecodedAt c p t 28 2 (.C_MV (r 9, r 10)) :=
  .compressed _ (by decide) (decode_84aa t (zca e f.stable))

theorem step28 (e : Loaded c l p s) (f : At c p s t 13 28) (x : Word) (hx : t.regs.get? .x10 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 28 2 .none]
      (update p t 28 2 .x9 x) ∧
    At c p s (update p t 28 2 .x9 x) 13 30 := by
  refine regStep e f (by decide) (by decide) (decoded28 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 28 2
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write9 u x
    have wr2 : (wX_bits (r 9) (0#64+x)).run u = .ok () (put u .x9 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 10) (r 9) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 28 (by decide)]
    rfl

theorem decoded30 (e : Loaded c l p s) (f : At c p s t 13 30) :
    DecodedAt c p t 30 4 (.LOAD (0, r 11, r 18, false, 8)) :=
  full (by decide) (by decide) (decode_0005b903 t (noLanding e f.stable))

theorem decoded34 (e : Loaded c l p s) (f : At c p s t 13 34) :
    DecodedAt c p t 34 2 (.C_LI (1, r 10)) :=
  .compressed _ (by decide) (decode_4505 t (zca e f.stable))

theorem step34 (e : Loaded c l p s) (f : At c p s t 13 34) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 34 2 .none]
      (update p t 34 2 .x10 1) ∧
    At c p s (update p t 34 2 .x10 1) 13 36 := by
  refine regStep e f (by decide) (by decide) (decoded34 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 34 2
    exact add_immediate 1 (r 0) (r 10) 0 rfl (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 34 (by decide)]
    rfl

theorem decoded36 (e : Loaded c l p s) (f : At c p s t 13 36) :
    DecodedAt c p t 36 2 (.C_ADDI4SPN (cr 3, 40)) :=
  .compressed _ (by decide) (decode_110c t (zca e f.stable))

theorem step36 (e : Loaded c l p s) (f : At c p s t 13 36) (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 36 2 .none]
      (update p t 36 2 .x11 (x+160)) ∧
    At c p s (update p t 36 2 .x11 (x+160)) 13 38 := by
  refine regStep e f (by decide) (by decide) (decoded36 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 36 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 160 (r 2) (r 11) x rx (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 36 (by decide)]
    rfl

theorem decoded38 (e : Loaded c l p s) (f : At c p s t 13 38) :
    DecodedAt c p t 38 4 (.ITYPE (113, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_07100893 t (noLanding e f.stable))

theorem step38 (e : Loaded c l p s) (f : At c p s t 13 38) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 38 4 .none]
      (update p t 38 4 .x17 113) ∧
    At c p s (update p t 38 4 .x17 113) 13 42 := by
  refine regStep e f (by decide) (by decide) (decoded38 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 38 4
    exact add_immediate 113 (r 0) (r 17) 0 rfl (write17 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 38 (by decide)]
    rfl

theorem decoded46 (e : Loaded c l p s) (f : At c p s t 13 46) :
    DecodedAt c p t 46 2 (.C_BNEZ (67, cr 2)) :=
  .compressed _ (by decide) (decode_e159 t (zca e f.stable))

theorem decoded48 (e : Loaded c l p s) (f : At c p s t 13 48) :
    DecodedAt c p t 48 2 (.C_LDSP (20, r 5)) :=
  .compressed _ (by decide) (decode_728a t (zca e f.stable))

theorem decoded50 (e : Loaded c l p s) (f : At c p s t 13 50) :
    DecodedAt c p t 50 2 (.C_LDSP (21, r 6)) :=
  .compressed _ (by decide) (decode_732a t (zca e f.stable))

theorem decoded52 (e : Loaded c l p s) (f : At c p s t 13 52) :
    DecodedAt c p t 52 4 (.UTYPE (244, r 7, .LUI)) :=
  full (by decide) (by decide) (decode_000f43b7 t (noLanding e f.stable))

theorem step52 (e : Loaded c l p s) (f : At c p s t 13 52) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 52 4 .none]
      (update p t 52 4 .x7 999424) ∧
    At c p s (update p t 52 4 .x7 999424) 13 56 := by
  refine regStep e f (by decide) (by decide) (decoded52 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 52 4
    change (execute_UTYPE 244 (r 7) .LUI).run u = _
    simp only [execute_UTYPE,run_bind,run_pure,write7]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 52 (by decide)]
    rfl

theorem decoded56 (e : Loaded c l p s) (f : At c p s t 13 56) :
    DecodedAt c p t 56 4 (.ITYPE (576, r 7, r 7, .ADDI)) :=
  full (by decide) (by decide) (decode_24038393 t (noLanding e f.stable))

theorem step56 (e : Loaded c l p s) (f : At c p s t 13 56) (x : Word) (hx : t.regs.get? .x7 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 56 4 .none]
      (update p t 56 4 .x7 (x+576)) ∧
    At c p s (update p t 56 4 .x7 (x+576)) 13 60 := by
  refine regStep e f (by decide) (by decide) (decoded56 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 56 4
    have rx := read7 u x ((read_put_other _ .nextPC .x7 _ (by decide)).trans hx)
    exact add_immediate 576 (r 7) (r 7) x rx (write7 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 56 (by decide)]
    rfl

theorem decoded60 (e : Loaded c l p s) (f : At c p s t 13 60) :
    DecodedAt c p t 60 4 (.MUL (r 7, r 5, r 5, mulLow)) :=
  full (by decide) (by decide) (decode_027282b3 t (noLanding e f.stable) (multiplyFeatures e f.stable).1 (multiplyFeatures e f.stable).2)

theorem step60 (e : Loaded c l p s) (f : At c p s t 13 60) (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x7 = some y) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 60 4 .none]
      (update p t 60 4 .x5 (x*y)) ∧
    At c p s (update p t 60 4 .x5 (x*y)) 13 64 := by
  refine regStep e f (by decide) (by decide) (decoded60 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 60 4
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read7 u y ((read_put_other _ .nextPC .x7 _ (by decide)).trans hy)
    exact executeMul u (r 5) (r 7) (r 5) x y rx ry _ (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 60 (by decide)]
    rfl

theorem decoded64 (e : Loaded c l p s) (f : At c p s t 13 64) :
    DecodedAt c p t 64 4 (.ITYPE (1000, r 0, r 28, .ADDI)) :=
  full (by decide) (by decide) (decode_3e800e13 t (noLanding e f.stable))

theorem step64 (e : Loaded c l p s) (f : At c p s t 13 64) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 64 4 .none]
      (update p t 64 4 .x28 1000) ∧
    At c p s (update p t 64 4 .x28 1000) 13 68 := by
  refine regStep e f (by decide) (by decide) (decoded64 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 64 4
    exact add_immediate 1000 (r 0) (r 28) 0 rfl (write28 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 64 (by decide)]
    rfl

theorem decoded68 (e : Loaded c l p s) (f : At c p s t 13 68) :
    DecodedAt c p t 68 4 (.DIV (r 28, r 6, r 6, true)) :=
  full (by decide) (by decide) (decode_03c35333 t (noLanding e f.stable) (multiplyFeatures e f.stable).1 (multiplyFeatures e f.stable).2)

theorem step68 (e : Loaded c l p s) (f : At c p s t 13 68) (x : Word) (hx : t.regs.get? .x6 = some x) (y : Word) (hy : t.regs.get? .x28 = some y) (nz : y ≠ 0) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 68 4 .none]
      (update p t 68 4 .x6 (x/y)) ∧
    At c p s (update p t 68 4 .x6 (x/y)) 13 72 := by
  refine regStep e f (by decide) (by decide) (decoded68 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 68 4
    have rx := read6 u x ((read_put_other _ .nextPC .x6 _ (by decide)).trans hx)
    have ry := read28 u y ((read_put_other _ .nextPC .x28 _ (by decide)).trans hy)
    exact executeDIV u (r 6) (r 28) (r 6) x y rx ry nz _ (write6 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 68 (by decide)]
    rfl

theorem decoded72 (e : Loaded c l p s) (f : At c p s t 13 72) :
    DecodedAt c p t 72 2 (.C_ADD (r 5, r 6)) :=
  .compressed _ (by decide) (decode_929a t (zca e f.stable))

theorem step72 (e : Loaded c l p s) (f : At c p s t 13 72) (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x6 = some y) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 72 2 .none]
      (update p t 72 2 .x5 (x+y)) ∧
    At c p s (update p t 72 2 .x5 (x+y)) 13 74 := by
  refine regStep e f (by decide) (by decide) (decoded72 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 72 2
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    exact executeAdd u (r 5) (r 6) (r 5) x y rx ry _ (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 72 (by decide)]
    rfl

theorem decoded74 (e : Loaded c l p s) (f : At c p s t 13 74) :
    DecodedAt c p t 74 4 (.RTYPE (r 5, r 18, r 29, .SUB)) :=
  full (by decide) (by decide) (decode_40590eb3 t (noLanding e f.stable))

theorem step74 (e : Loaded c l p s) (f : At c p s t 13 74) (x : Word) (hx : t.regs.get? .x18 = some x) (y : Word) (hy : t.regs.get? .x5 = some y) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 74 4 .none]
      (update p t 74 4 .x29 (x-y)) ∧
    At c p s (update p t 74 4 .x29 (x-y)) 13 78 := by
  refine regStep e f (by decide) (by decide) (decoded74 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 74 4
    have rx := read18 u x ((read_put_other _ .nextPC .x18 _ (by decide)).trans hx)
    have ry := read5 u y ((read_put_other _ .nextPC .x5 _ (by decide)).trans hy)
    exact executeSub u (r 18) (r 5) (r 29) x y rx ry _ (write29 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 74 (by decide)]
    rfl

theorem decoded78 (e : Loaded c l p s) (f : At c p s t 13 78) :
    DecodedAt c p t 78 4 (.BTYPE (6, r 5, r 18, .BGEU)) :=
  full (by decide) (by decide) (decode_00597363 t (noLanding e f.stable))

theorem decoded82 (e : Loaded c l p s) (f : At c p s t 13 82) :
    DecodedAt c p t 82 2 (.C_LI (0, r 29)) :=
  .compressed _ (by decide) (decode_4e81 t (zca e f.stable))

theorem step82 (e : Loaded c l p s) (f : At c p s t 13 82) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 82 2 .none]
      (update p t 82 2 .x29 0) ∧
    At c p s (update p t 82 2 .x29 0) 13 84 := by
  refine regStep e f (by decide) (by decide) (decoded82 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 82 2
    exact add_immediate 0 (r 0) (r 29) 0 rfl (write29 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 82 (by decide)]
    rfl

theorem decoded84 (e : Loaded c l p s) (f : At c p s t 13 84) :
    DecodedAt c p t 84 4 (.UTYPE (14648, r 30, .LUI)) :=
  full (by decide) (by decide) (decode_03938f37 t (noLanding e f.stable))

theorem step84 (e : Loaded c l p s) (f : At c p s t 13 84) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 84 4 .none]
      (update p t 84 4 .x30 59998208) ∧
    At c p s (update p t 84 4 .x30 59998208) 13 88 := by
  refine regStep e f (by decide) (by decide) (decoded84 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 84 4
    change (execute_UTYPE 14648 (r 30) .LUI).run u = _
    simp only [execute_UTYPE,run_bind,run_pure,write30]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 84 (by decide)]
    rfl

theorem decoded88 (e : Loaded c l p s) (f : At c p s t 13 88) :
    DecodedAt c p t 88 4 (.ITYPE (1792, r 30, r 30, .ADDI)) :=
  full (by decide) (by decide) (decode_700f0f13 t (noLanding e f.stable))

theorem step88 (e : Loaded c l p s) (f : At c p s t 13 88) (x : Word) (hx : t.regs.get? .x30 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 88 4 .none]
      (update p t 88 4 .x30 (x+1792)) ∧
    At c p s (update p t 88 4 .x30 (x+1792)) 13 92 := by
  refine regStep e f (by decide) (by decide) (decoded88 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 88 4
    have rx := read30 u x ((read_put_other _ .nextPC .x30 _ (by decide)).trans hx)
    exact add_immediate 1792 (r 30) (r 30) x rx (write30 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 88 (by decide)]
    rfl

theorem decoded92 (e : Loaded c l p s) (f : At c p s t 13 92) :
    DecodedAt c p t 92 4 (.BTYPE (6, r 30, r 29, .BLTU)) :=
  full (by decide) (by decide) (decode_01eee363 t (noLanding e f.stable))

theorem decoded96 (e : Loaded c l p s) (f : At c p s t 13 96) :
    DecodedAt c p t 96 2 (.C_MV (r 29, r 30)) :=
  .compressed _ (by decide) (decode_8efa t (zca e f.stable))

theorem step96 (e : Loaded c l p s) (f : At c p s t 13 96) (x : Word) (hx : t.regs.get? .x30 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 96 2 .none]
      (update p t 96 2 .x29 x) ∧
    At c p s (update p t 96 2 .x29 x) 13 98 := by
  refine regStep e f (by decide) (by decide) (decoded96 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 96 2
    have rx := read30 u x ((read_put_other _ .nextPC .x30 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write29 u x
    have wr2 : (wX_bits (r 29) (0#64+x)).run u = .ok () (put u .x29 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 30) (r 29) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 96 (by decide)]
    rfl

theorem decoded98 (e : Loaded c l p s) (f : At c p s t 13 98) :
    DecodedAt c p t 98 4 (.DIV (r 7, r 29, r 30, true)) :=
  full (by decide) (by decide) (decode_027edf33 t (noLanding e f.stable) (multiplyFeatures e f.stable).1 (multiplyFeatures e f.stable).2)

theorem step98 (e : Loaded c l p s) (f : At c p s t 13 98) (x : Word) (hx : t.regs.get? .x29 = some x) (y : Word) (hy : t.regs.get? .x7 = some y) (nz : y ≠ 0) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 98 4 .none]
      (update p t 98 4 .x30 (x/y)) ∧
    At c p s (update p t 98 4 .x30 (x/y)) 13 102 := by
  refine regStep e f (by decide) (by decide) (decoded98 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 98 4
    have rx := read29 u x ((read_put_other _ .nextPC .x29 _ (by decide)).trans hx)
    have ry := read7 u y ((read_put_other _ .nextPC .x7 _ (by decide)).trans hy)
    exact executeDIV u (r 29) (r 7) (r 30) x y rx ry nz _ (write30 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 98 (by decide)]
    rfl

theorem decoded102 (e : Loaded c l p s) (f : At c p s t 13 102) :
    DecodedAt c p t 102 4 (.REM (r 7, r 29, r 31, true)) :=
  full (by decide) (by decide) (decode_027effb3 t (noLanding e f.stable) (multiplyFeatures e f.stable).1 (multiplyFeatures e f.stable).2)

theorem step102 (e : Loaded c l p s) (f : At c p s t 13 102) (x : Word) (hx : t.regs.get? .x29 = some x) (y : Word) (hy : t.regs.get? .x7 = some y) (nz : y ≠ 0) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 102 4 .none]
      (update p t 102 4 .x31 (x%y)) ∧
    At c p s (update p t 102 4 .x31 (x%y)) 13 106 := by
  refine regStep e f (by decide) (by decide) (decoded102 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 102 4
    have rx := read29 u x ((read_put_other _ .nextPC .x29 _ (by decide)).trans hx)
    have ry := read7 u y ((read_put_other _ .nextPC .x7 _ (by decide)).trans hy)
    exact executeREM u (r 29) (r 7) (r 31) x y rx ry nz _ (write31 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 102 (by decide)]
    rfl

theorem decoded106 (e : Loaded c l p s) (f : At c p s t 13 106) :
    DecodedAt c p t 106 4 (.MUL (r 28, r 31, r 31, mulLow)) :=
  full (by decide) (by decide) (decode_03cf8fb3 t (noLanding e f.stable) (multiplyFeatures e f.stable).1 (multiplyFeatures e f.stable).2)

theorem step106 (e : Loaded c l p s) (f : At c p s t 13 106) (x : Word) (hx : t.regs.get? .x31 = some x) (y : Word) (hy : t.regs.get? .x28 = some y) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 106 4 .none]
      (update p t 106 4 .x31 (x*y)) ∧
    At c p s (update p t 106 4 .x31 (x*y)) 13 110 := by
  refine regStep e f (by decide) (by decide) (decoded106 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 106 4
    have rx := read31 u x ((read_put_other _ .nextPC .x31 _ (by decide)).trans hx)
    have ry := read28 u y ((read_put_other _ .nextPC .x28 _ (by decide)).trans hy)
    exact executeMul u (r 31) (r 28) (r 31) x y rx ry _ (write31 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 106 (by decide)]
    rfl

theorem decoded110 (e : Loaded c l p s) (f : At c p s t 13 110) :
    DecodedAt c p t 110 2 (.C_SDSP (18, r 30)) :=
  .compressed _ (by decide) (decode_e97a t (zca e f.stable))

theorem decoded112 (e : Loaded c l p s) (f : At c p s t 13 112) :
    DecodedAt c p t 112 2 (.C_SDSP (19, r 31)) :=
  .compressed _ (by decide) (decode_ed7e t (zca e f.stable))

theorem decoded114 (e : Loaded c l p s) (f : At c p s t 13 114) :
    DecodedAt c p t 114 4 (.LOAD (8, r 9, r 19, false, 8)) :=
  full (by decide) (by decide) (decode_0084b983 t (noLanding e f.stable))

theorem decoded118 (e : Loaded c l p s) (f : At c p s t 13 118) :
    DecodedAt c p t 118 2 (.C_LI (0, r 20)) :=
  .compressed _ (by decide) (decode_4a01 t (zca e f.stable))

theorem step118 (e : Loaded c l p s) (f : At c p s t 13 118) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 118 2 .none]
      (update p t 118 2 .x20 0) ∧
    At c p s (update p t 118 2 .x20 0) 13 120 := by
  refine regStep e f (by decide) (by decide) (decoded118 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 118 2
    exact add_immediate 0 (r 0) (r 20) 0 rfl (write20 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 118 (by decide)]
    rfl

theorem decoded120 (e : Loaded c l p s) (f : At c p s t 13 120) :
    DecodedAt c p t 120 4 (.BTYPE (42, r 19, r 20, .BGEU)) :=
  full (by decide) (by decide) (decode_033a7563 t (noLanding e f.stable))

theorem decoded124 (e : Loaded c l p s) (f : At c p s t 13 124) :
    DecodedAt c p t 124 4 (.ITYPE (40, r 0, r 6, .ADDI)) :=
  full (by decide) (by decide) (decode_02800313 t (noLanding e f.stable))

theorem step124 (e : Loaded c l p s) (f : At c p s t 13 124) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 124 4 .none]
      (update p t 124 4 .x6 40) ∧
    At c p s (update p t 124 4 .x6 40) 13 128 := by
  refine regStep e f (by decide) (by decide) (decoded124 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 124 4
    exact add_immediate 40 (r 0) (r 6) 0 rfl (write6 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 124 (by decide)]
    rfl

theorem decoded128 (e : Loaded c l p s) (f : At c p s t 13 128) :
    DecodedAt c p t 128 4 (.MUL (r 6, r 20, r 5, mulLow)) :=
  full (by decide) (by decide) (decode_026a02b3 t (noLanding e f.stable) (multiplyFeatures e f.stable).1 (multiplyFeatures e f.stable).2)

theorem step128 (e : Loaded c l p s) (f : At c p s t 13 128) (x : Word) (hx : t.regs.get? .x20 = some x) (y : Word) (hy : t.regs.get? .x6 = some y) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 128 4 .none]
      (update p t 128 4 .x5 (x*y)) ∧
    At c p s (update p t 128 4 .x5 (x*y)) 13 132 := by
  refine regStep e f (by decide) (by decide) (decoded128 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 128 4
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    exact executeMul u (r 20) (r 6) (r 5) x y rx ry _ (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 128 (by decide)]
    rfl

theorem decoded132 (e : Loaded c l p s) (f : At c p s t 13 132) :
    DecodedAt c p t 132 2 (.C_ADD (r 5, r 9)) :=
  .compressed _ (by decide) (decode_92a6 t (zca e f.stable))

theorem step132 (e : Loaded c l p s) (f : At c p s t 13 132) (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x9 = some y) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 132 2 .none]
      (update p t 132 2 .x5 (x+y)) ∧
    At c p s (update p t 132 2 .x5 (x+y)) 13 134 := by
  refine regStep e f (by decide) (by decide) (decoded132 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 132 2
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read9 u y ((read_put_other _ .nextPC .x9 _ (by decide)).trans hy)
    exact executeAdd u (r 5) (r 9) (r 5) x y rx ry _ (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 132 (by decide)]
    rfl

theorem decoded134 (e : Loaded c l p s) (f : At c p s t 13 134) :
    DecodedAt c p t 134 4 (.LOAD (16, r 5, r 5, false, 8)) :=
  full (by decide) (by decide) (decode_0102b283 t (noLanding e f.stable))

theorem decoded138 (e : Loaded c l p s) (f : At c p s t 13 138) :
    DecodedAt c p t 138 4 (.ITYPE (112, r 2, r 6, .ADDI)) :=
  full (by decide) (by decide) (decode_07010313 t (noLanding e f.stable))

theorem step138 (e : Loaded c l p s) (f : At c p s t 13 138) (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 138 4 .none]
      (update p t 138 4 .x6 (x+112)) ∧
    At c p s (update p t 138 4 .x6 (x+112)) 13 142 := by
  refine regStep e f (by decide) (by decide) (decoded138 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 138 4
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 112 (r 2) (r 6) x rx (write6 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 138 (by decide)]
    rfl

theorem decoded142 (e : Loaded c l p s) (f : At c p s t 13 142) :
    DecodedAt c p t 142 4 (.SHIFTIOP (3, r 20, r 7, .SLLI)) :=
  full (by decide) (by decide) (decode_003a1393 t (noLanding e f.stable))

theorem step142 (e : Loaded c l p s) (f : At c p s t 13 142) (x : Word) (hx : t.regs.get? .x20 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 142 4 .none]
      (update p t 142 4 .x7 (x <<< 3)) ∧
    At c p s (update p t 142 4 .x7 (x <<< 3)) 13 146 := by
  refine regStep e f (by decide) (by decide) (decoded142 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 142 4
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    change (execute_SHIFTIOP 3 (r 20) (r 7) .SLLI).run u = _
    simp only [execute_SHIFTIOP, run_bind, run_pure, rx, write7]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 142 (by decide)]
    rfl

theorem decoded146 (e : Loaded c l p s) (f : At c p s t 13 146) :
    DecodedAt c p t 146 2 (.C_ADD (r 6, r 7)) :=
  .compressed _ (by decide) (decode_931e t (zca e f.stable))

theorem step146 (e : Loaded c l p s) (f : At c p s t 13 146) (x : Word) (hx : t.regs.get? .x6 = some x) (y : Word) (hy : t.regs.get? .x7 = some y) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 146 2 .none]
      (update p t 146 2 .x6 (x+y)) ∧
    At c p s (update p t 146 2 .x6 (x+y)) 13 148 := by
  refine regStep e f (by decide) (by decide) (decoded146 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 146 2
    have rx := read6 u x ((read_put_other _ .nextPC .x6 _ (by decide)).trans hx)
    have ry := read7 u y ((read_put_other _ .nextPC .x7 _ (by decide)).trans hy)
    exact executeAdd u (r 6) (r 7) (r 6) x y rx ry _ (write6 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 146 (by decide)]
    rfl

theorem decoded148 (e : Loaded c l p s) (f : At c p s t 13 148) :
    DecodedAt c p t 148 4 (.STORE (0, r 5, r 6, 4)) :=
  full (by decide) (by decide) (decode_00532023 t (noLanding e f.stable))

theorem decoded152 (e : Loaded c l p s) (f : At c p s t 13 152) :
    DecodedAt c p t 152 2 (.C_LI (1, r 7)) :=
  .compressed _ (by decide) (decode_4385 t (zca e f.stable))

theorem step152 (e : Loaded c l p s) (f : At c p s t 13 152) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 152 2 .none]
      (update p t 152 2 .x7 1) ∧
    At c p s (update p t 152 2 .x7 1) 13 154 := by
  refine regStep e f (by decide) (by decide) (decoded152 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 152 2
    exact add_immediate 1 (r 0) (r 7) 0 rfl (write7 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 152 (by decide)]
    rfl

theorem decoded154 (e : Loaded c l p s) (f : At c p s t 13 154) :
    DecodedAt c p t 154 4 (.STORE (4, r 7, r 6, 4)) :=
  full (by decide) (by decide) (decode_00732223 t (noLanding e f.stable))

theorem decoded158 (e : Loaded c l p s) (f : At c p s t 13 158) :
    DecodedAt c p t 158 2 (.C_ADDI (1, r 20)) :=
  .compressed _ (by decide) (decode_0a05 t (zca e f.stable))

theorem step158 (e : Loaded c l p s) (f : At c p s t 13 158) (x : Word) (hx : t.regs.get? .x20 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 158 2 .none]
      (update p t 158 2 .x20 (x+1)) ∧
    At c p s (update p t 158 2 .x20 (x+1)) 13 160 := by
  refine regStep e f (by decide) (by decide) (decoded158 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 158 2
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    exact add_immediate 1 (r 20) (r 20) x rx (write20 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 158 (by decide)]
    rfl

theorem decoded160 (e : Loaded c l p s) (f : At c p s t 13 160) :
    DecodedAt c p t 160 2 (.C_J (-20)) :=
  .compressed _ (by decide) (decode_bfe1 t (zca e f.stable))

theorem decoded162 (e : Loaded c l p s) (f : At c p s t 13 162) :
    DecodedAt c p t 162 2 (.C_ADDI4SPN (cr 2, 28)) :=
  .compressed _ (by decide) (decode_1888 t (zca e f.stable))

theorem step162 (e : Loaded c l p s) (f : At c p s t 13 162) (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 162 2 .none]
      (update p t 162 2 .x10 (x+112)) ∧
    At c p s (update p t 162 2 .x10 (x+112)) 13 164 := by
  refine regStep e f (by decide) (by decide) (decoded162 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 162 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 112 (r 2) (r 10) x rx (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 162 (by decide)]
    rfl

theorem decoded164 (e : Loaded c l p s) (f : At c p s t 13 164) :
    DecodedAt c p t 164 2 (.C_MV (r 11, r 19)) :=
  .compressed _ (by decide) (decode_85ce t (zca e f.stable))

theorem step164 (e : Loaded c l p s) (f : At c p s t 13 164) (x : Word) (hx : t.regs.get? .x19 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 164 2 .none]
      (update p t 164 2 .x11 x) ∧
    At c p s (update p t 164 2 .x11 x) 13 166 := by
  refine regStep e f (by decide) (by decide) (decoded164 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 164 2
    have rx := read19 u x ((read_put_other _ .nextPC .x19 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write11 u x
    have wr2 : (wX_bits (r 11) (0#64+x)).run u = .ok () (put u .x11 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 19) (r 11) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 164 (by decide)]
    rfl

theorem decoded166 (e : Loaded c l p s) (f : At c p s t 13 166) :
    DecodedAt c p t 166 2 (.C_ADDI4SPN (cr 4, 36)) :=
  .compressed _ (by decide) (decode_0910 t (zca e f.stable))

theorem step166 (e : Loaded c l p s) (f : At c p s t 13 166) (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 166 2 .none]
      (update p t 166 2 .x12 (x+144)) ∧
    At c p s (update p t 166 2 .x12 (x+144)) 13 168 := by
  refine regStep e f (by decide) (by decide) (decoded166 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 166 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 144 (r 2) (r 12) x rx (write12 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 166 (by decide)]
    rfl

theorem decoded168 (e : Loaded c l p s) (f : At c p s t 13 168) :
    DecodedAt c p t 168 2 (.C_LI (0, r 13)) :=
  .compressed _ (by decide) (decode_4681 t (zca e f.stable))

theorem step168 (e : Loaded c l p s) (f : At c p s t 13 168) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 168 2 .none]
      (update p t 168 2 .x13 0) ∧
    At c p s (update p t 168 2 .x13 0) 13 170 := by
  refine regStep e f (by decide) (by decide) (decoded168 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 168 2
    exact add_immediate 0 (r 0) (r 13) 0 rfl (write13 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 168 (by decide)]
    rfl

theorem decoded170 (e : Loaded c l p s) (f : At c p s t 13 170) :
    DecodedAt c p t 170 2 (.C_LI (8, r 14)) :=
  .compressed _ (by decide) (decode_4721 t (zca e f.stable))

theorem step170 (e : Loaded c l p s) (f : At c p s t 13 170) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 170 2 .none]
      (update p t 170 2 .x14 8) ∧
    At c p s (update p t 170 2 .x14 8) 13 172 := by
  refine regStep e f (by decide) (by decide) (decoded170 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 170 2
    exact add_immediate 8 (r 0) (r 14) 0 rfl (write14 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 170 (by decide)]
    rfl

theorem decoded172 (e : Loaded c l p s) (f : At c p s t 13 172) :
    DecodedAt c p t 172 4 (.ITYPE (73, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_04900893 t (noLanding e f.stable))

theorem step172 (e : Loaded c l p s) (f : At c p s t 13 172) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 172 4 .none]
      (update p t 172 4 .x17 73) ∧
    At c p s (update p t 172 4 .x17 73) 13 176 := by
  refine regStep e f (by decide) (by decide) (decoded172 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 172 4
    exact add_immediate 73 (r 0) (r 17) 0 rfl (write17 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 172 (by decide)]
    rfl

theorem decoded180 (e : Loaded c l p s) (f : At c p s t 13 180) :
    DecodedAt c p t 180 2 (.C_LI (0, r 10)) :=
  .compressed _ (by decide) (decode_4501 t (zca e f.stable))

theorem step180 (e : Loaded c l p s) (f : At c p s t 13 180) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 180 2 .none]
      (update p t 180 2 .x10 0) ∧
    At c p s (update p t 180 2 .x10 0) 13 182 := by
  refine regStep e f (by decide) (by decide) (decoded180 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 180 2
    exact add_immediate 0 (r 0) (r 10) 0 rfl (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 180 (by decide)]
    rfl


end Quic.ShellTime.RISCV64.WaitProof
