import Proofs.QuicShellClockRISCV64Epilogue
import Proofs.QuicShellClockFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.ClockProof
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
    (site : off ∈ offsets) (away : off ∉ traps .clock)
    (dec : DecodedAt c p t off width inst)
    (reg : Register) (value : RegisterType reg) (allow : reg ∈ mutableRegs)
    (nn : .nextPC ≠ reg) (ns : .x2 ≠ reg)
    (effect : (executeSite inst).run (stage p t off width) =
      .ok (.Retire_Success ()) (put (stage p t off width) reg value))
    (obs : observe .clock p t = some ev) :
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

theorem read17 (s : RAMMachine) (value : Address) (known : s.regs.get? .x17 = some value) :
    (rX_bits (r 17)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 value known]

theorem write17 (s : RAMMachine) (value : Address) :
    (wX_bits (r 17) value).run s = .ok () (put s .x17 value) := rfl

theorem read28 (s : RAMMachine) (value : Address) (known : s.regs.get? .x28 = some value) :
    (rX_bits (r 28)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 value known]

theorem write28 (s : RAMMachine) (value : Address) :
    (wX_bits (r 28) value).run s = .ok () (put s .x28 value) := rfl

theorem read31 (s : RAMMachine) (value : Address) (known : s.regs.get? .x31 = some value) :
    (rX_bits (r 31)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x31 value known]

theorem write31 (s : RAMMachine) (value : Address) :
    (wX_bits (r 31) value).run s = .ok () (put s .x31 value) := rfl

theorem decoded28 (e : Loaded c l p s) (f : At c p s t 13 28) :
    DecodedAt c p t 28 2 (.C_MV (r 9, r 10)) :=
  .compressed _ (by decide) (decode_84aa t (zca e f.stable))

theorem step28 (e : Loaded c l p s) (f : At c p s t 13 28) (x : Word) (hx : t.regs.get? .x10 = some x) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 28 2 .none]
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
    DecodedAt c p t 30 2 (.C_LI (1, r 10)) :=
  .compressed _ (by decide) (decode_4505 t (zca e f.stable))

theorem step30 (e : Loaded c l p s) (f : At c p s t 13 30) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 30 2 .none]
      (update p t 30 2 .x10 1) ∧
    At c p s (update p t 30 2 .x10 1) 13 32 := by
  refine regStep e f (by decide) (by decide) (decoded30 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 30 2
    exact add_immediate 1 (r 0) (r 10) 0 rfl (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 30 (by decide)]
    rfl

theorem decoded32 (e : Loaded c l p s) (f : At c p s t 13 32) :
    DecodedAt c p t 32 2 (.C_ADDI4SPN (cr 3, 28)) :=
  .compressed _ (by decide) (decode_188c t (zca e f.stable))

theorem step32 (e : Loaded c l p s) (f : At c p s t 13 32) (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 32 2 .none]
      (update p t 32 2 .x11 (x+112)) ∧
    At c p s (update p t 32 2 .x11 (x+112)) 13 34 := by
  refine regStep e f (by decide) (by decide) (decoded32 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 32 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 112 (r 2) (r 11) x rx (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 32 (by decide)]
    rfl

theorem decoded34 (e : Loaded c l p s) (f : At c p s t 13 34) :
    DecodedAt c p t 34 4 (.ITYPE (113, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_07100893 t (noLanding e f.stable))

theorem step34 (e : Loaded c l p s) (f : At c p s t 13 34) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 34 4 .none]
      (update p t 34 4 .x17 113) ∧
    At c p s (update p t 34 4 .x17 113) 13 38 := by
  refine regStep e f (by decide) (by decide) (decoded34 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 34 4
    exact add_immediate 113 (r 0) (r 17) 0 rfl (write17 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 34 (by decide)]
    rfl

theorem decoded42 (e : Loaded c l p s) (f : At c p s t 13 42) :
    DecodedAt c p t 42 2 (.C_LUI (-1, r 31)) :=
  .compressed _ (by decide) (decode_7ffd t (zca e f.stable))

theorem step42 (e : Loaded c l p s) (f : At c p s t 13 42) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 42 2 .none]
      (update p t 42 2 .x31 (-4096)) ∧
    At c p s (update p t 42 2 .x31 (-4096)) 13 44 := by
  refine regStep e f (by decide) (by decide) (decoded42 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 42 2
    change (execute_UTYPE 1048575 (r 31) .LUI).run u = _
    simp only [execute_UTYPE,run_bind,run_pure,write31]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 42 (by decide)]
    rfl

theorem decoded44 (e : Loaded c l p s) (f : At c p s t 13 44) :
    DecodedAt c p t 44 2 (.C_ADDI (1, r 31)) :=
  .compressed _ (by decide) (decode_0f85 t (zca e f.stable))

theorem step44 (e : Loaded c l p s) (f : At c p s t 13 44) (x : Word) (hx : t.regs.get? .x31 = some x) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 44 2 .none]
      (update p t 44 2 .x31 (x+1)) ∧
    At c p s (update p t 44 2 .x31 (x+1)) 13 46 := by
  refine regStep e f (by decide) (by decide) (decoded44 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 44 2
    have rx := read31 u x ((read_put_other _ .nextPC .x31 _ (by decide)).trans hx)
    exact add_immediate 1 (r 31) (r 31) x rx (write31 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 44 (by decide)]
    rfl

theorem decoded46 (e : Loaded c l p s) (f : At c p s t 13 46) :
    DecodedAt c p t 46 4 (.BTYPE (106, r 31, r 10, .BGEU)) :=
  full (by decide) (by decide) (decode_07f57563 t (noLanding e f.stable))

theorem decoded50 (e : Loaded c l p s) (f : At c p s t 13 50) :
    DecodedAt c p t 50 2 (.C_LDSP (14, r 5)) :=
  .compressed _ (by decide) (decode_72c6 t (zca e f.stable))

theorem decoded52 (e : Loaded c l p s) (f : At c p s t 13 52) :
    DecodedAt c p t 52 2 (.C_LDSP (15, r 6)) :=
  .compressed _ (by decide) (decode_7366 t (zca e f.stable))

theorem decoded54 (e : Loaded c l p s) (f : At c p s t 13 54) :
    DecodedAt c p t 54 4 (.UTYPE (244, r 7, .LUI)) :=
  full (by decide) (by decide) (decode_000f43b7 t (noLanding e f.stable))

theorem step54 (e : Loaded c l p s) (f : At c p s t 13 54) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 54 4 .none]
      (update p t 54 4 .x7 999424) ∧
    At c p s (update p t 54 4 .x7 999424) 13 58 := by
  refine regStep e f (by decide) (by decide) (decoded54 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 54 4
    change (execute_UTYPE 244 (r 7) .LUI).run u = _
    simp only [execute_UTYPE,run_bind,run_pure,write7]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 54 (by decide)]
    rfl

theorem decoded58 (e : Loaded c l p s) (f : At c p s t 13 58) :
    DecodedAt c p t 58 4 (.ITYPE (576, r 7, r 7, .ADDI)) :=
  full (by decide) (by decide) (decode_24038393 t (noLanding e f.stable))

theorem step58 (e : Loaded c l p s) (f : At c p s t 13 58) (x : Word) (hx : t.regs.get? .x7 = some x) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 58 4 .none]
      (update p t 58 4 .x7 (x+576)) ∧
    At c p s (update p t 58 4 .x7 (x+576)) 13 62 := by
  refine regStep e f (by decide) (by decide) (decoded58 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 58 4
    have rx := read7 u x ((read_put_other _ .nextPC .x7 _ (by decide)).trans hx)
    exact add_immediate 576 (r 7) (r 7) x rx (write7 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 58 (by decide)]
    rfl

theorem decoded62 (e : Loaded c l p s) (f : At c p s t 13 62) :
    DecodedAt c p t 62 4 (.MUL (r 7, r 5, r 5, mulLow)) :=
  full (by decide) (by decide) (decode_027282b3 t (noLanding e f.stable) (multiplyFeatures e f.stable).1 (multiplyFeatures e f.stable).2)

theorem step62 (e : Loaded c l p s) (f : At c p s t 13 62) (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x7 = some y) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 62 4 .none]
      (update p t 62 4 .x5 (x*y)) ∧
    At c p s (update p t 62 4 .x5 (x*y)) 13 66 := by
  refine regStep e f (by decide) (by decide) (decoded62 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 62 4
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read7 u y ((read_put_other _ .nextPC .x7 _ (by decide)).trans hy)
    exact executeMul u (r 5) (r 7) (r 5) x y rx ry _ (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 62 (by decide)]
    rfl

theorem decoded66 (e : Loaded c l p s) (f : At c p s t 13 66) :
    DecodedAt c p t 66 4 (.ITYPE (1000, r 0, r 28, .ADDI)) :=
  full (by decide) (by decide) (decode_3e800e13 t (noLanding e f.stable))

theorem step66 (e : Loaded c l p s) (f : At c p s t 13 66) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 66 4 .none]
      (update p t 66 4 .x28 1000) ∧
    At c p s (update p t 66 4 .x28 1000) 13 70 := by
  refine regStep e f (by decide) (by decide) (decoded66 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 66 4
    exact add_immediate 1000 (r 0) (r 28) 0 rfl (write28 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 66 (by decide)]
    rfl

theorem decoded70 (e : Loaded c l p s) (f : At c p s t 13 70) :
    DecodedAt c p t 70 4 (.DIV (r 28, r 6, r 6, true)) :=
  full (by decide) (by decide) (decode_03c35333 t (noLanding e f.stable) (multiplyFeatures e f.stable).1 (multiplyFeatures e f.stable).2)

theorem step70 (e : Loaded c l p s) (f : At c p s t 13 70) (x : Word) (hx : t.regs.get? .x6 = some x) (y : Word) (hy : t.regs.get? .x28 = some y) (nz : y ≠ 0) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 70 4 .none]
      (update p t 70 4 .x6 (x/y)) ∧
    At c p s (update p t 70 4 .x6 (x/y)) 13 74 := by
  refine regStep e f (by decide) (by decide) (decoded70 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 70 4
    have rx := read6 u x ((read_put_other _ .nextPC .x6 _ (by decide)).trans hx)
    have ry := read28 u y ((read_put_other _ .nextPC .x28 _ (by decide)).trans hy)
    exact executeDIV u (r 6) (r 28) (r 6) x y rx ry nz _ (write6 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 70 (by decide)]
    rfl

theorem decoded74 (e : Loaded c l p s) (f : At c p s t 13 74) :
    DecodedAt c p t 74 2 (.C_ADD (r 5, r 6)) :=
  .compressed _ (by decide) (decode_929a t (zca e f.stable))

theorem step74 (e : Loaded c l p s) (f : At c p s t 13 74) (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x6 = some y) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 74 2 .none]
      (update p t 74 2 .x5 (x+y)) ∧
    At c p s (update p t 74 2 .x5 (x+y)) 13 76 := by
  refine regStep e f (by decide) (by decide) (decoded74 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 74 2
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    exact executeAdd u (r 5) (r 6) (r 5) x y rx ry _ (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 74 (by decide)]
    rfl

theorem decoded76 (e : Loaded c l p s) (f : At c p s t 13 76) :
    DecodedAt c p t 76 4 (.STORE (0, r 5, r 9, 8)) :=
  full (by decide) (by decide) (decode_0054b023 t (noLanding e f.stable))

theorem decoded80 (e : Loaded c l p s) (f : At c p s t 13 80) :
    DecodedAt c p t 80 2 (.C_LI (0, r 10)) :=
  .compressed _ (by decide) (decode_4501 t (zca e f.stable))

theorem step80 (e : Loaded c l p s) (f : At c p s t 13 80) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 80 2 .none]
      (update p t 80 2 .x10 0) ∧
    At c p s (update p t 80 2 .x10 0) 13 82 := by
  refine regStep e f (by decide) (by decide) (decoded80 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 80 2
    exact add_immediate 0 (r 0) (r 10) 0 rfl (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 80 (by decide)]
    rfl

theorem decoded82 (e : Loaded c l p s) (f : At c p s t 13 82) :
    DecodedAt c p t 82 2 (.C_ADDI4SPN (cr 3, 28)) :=
  .compressed _ (by decide) (decode_188c t (zca e f.stable))

theorem step82 (e : Loaded c l p s) (f : At c p s t 13 82) (x : Word) (hx : t.regs.get? .x2 = some x) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 82 2 .none]
      (update p t 82 2 .x11 (x+112)) ∧
    At c p s (update p t 82 2 .x11 (x+112)) 13 84 := by
  refine regStep e f (by decide) (by decide) (decoded82 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 82 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans hx)
    exact add_immediate 112 (r 2) (r 11) x rx (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 82 (by decide)]
    rfl

theorem decoded84 (e : Loaded c l p s) (f : At c p s t 13 84) :
    DecodedAt c p t 84 4 (.ITYPE (113, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_07100893 t (noLanding e f.stable))

theorem step84 (e : Loaded c l p s) (f : At c p s t 13 84) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 84 4 .none]
      (update p t 84 4 .x17 113) ∧
    At c p s (update p t 84 4 .x17 113) 13 88 := by
  refine regStep e f (by decide) (by decide) (decoded84 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 84 4
    exact add_immediate 113 (r 0) (r 17) 0 rfl (write17 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 84 (by decide)]
    rfl

theorem decoded92 (e : Loaded c l p s) (f : At c p s t 13 92) :
    DecodedAt c p t 92 2 (.C_LUI (-1, r 31)) :=
  .compressed _ (by decide) (decode_7ffd t (zca e f.stable))

theorem step92 (e : Loaded c l p s) (f : At c p s t 13 92) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 92 2 .none]
      (update p t 92 2 .x31 (-4096)) ∧
    At c p s (update p t 92 2 .x31 (-4096)) 13 94 := by
  refine regStep e f (by decide) (by decide) (decoded92 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 92 2
    change (execute_UTYPE 1048575 (r 31) .LUI).run u = _
    simp only [execute_UTYPE,run_bind,run_pure,write31]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 92 (by decide)]
    rfl

theorem decoded94 (e : Loaded c l p s) (f : At c p s t 13 94) :
    DecodedAt c p t 94 2 (.C_ADDI (1, r 31)) :=
  .compressed _ (by decide) (decode_0f85 t (zca e f.stable))

theorem step94 (e : Loaded c l p s) (f : At c p s t 13 94) (x : Word) (hx : t.regs.get? .x31 = some x) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 94 2 .none]
      (update p t 94 2 .x31 (x+1)) ∧
    At c p s (update p t 94 2 .x31 (x+1)) 13 96 := by
  refine regStep e f (by decide) (by decide) (decoded94 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 94 2
    have rx := read31 u x ((read_put_other _ .nextPC .x31 _ (by decide)).trans hx)
    exact add_immediate 1 (r 31) (r 31) x rx (write31 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 94 (by decide)]
    rfl

theorem decoded96 (e : Loaded c l p s) (f : At c p s t 13 96) :
    DecodedAt c p t 96 4 (.BTYPE (56, r 31, r 10, .BGEU)) :=
  full (by decide) (by decide) (decode_03f57c63 t (noLanding e f.stable))

theorem decoded100 (e : Loaded c l p s) (f : At c p s t 13 100) :
    DecodedAt c p t 100 2 (.C_LDSP (14, r 5)) :=
  .compressed _ (by decide) (decode_72c6 t (zca e f.stable))

theorem decoded102 (e : Loaded c l p s) (f : At c p s t 13 102) :
    DecodedAt c p t 102 4 (.STORE (8, r 5, r 9, 8)) :=
  full (by decide) (by decide) (decode_0054b423 t (noLanding e f.stable))

theorem decoded106 (e : Loaded c l p s) (f : At c p s t 13 106) :
    DecodedAt c p t 106 2 (.C_LI (0, r 18)) :=
  .compressed _ (by decide) (decode_4901 t (zca e f.stable))

theorem step106 (e : Loaded c l p s) (f : At c p s t 13 106) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 106 2 .none]
      (update p t 106 2 .x18 0) ∧
    At c p s (update p t 106 2 .x18 0) 13 108 := by
  refine regStep e f (by decide) (by decide) (decoded106 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 106 2
    exact add_immediate 0 (r 0) (r 18) 0 rfl (write18 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 106 (by decide)]
    rfl

theorem decoded108 (e : Loaded c l p s) (f : At c p s t 13 108) :
    DecodedAt c p t 108 4 (.ITYPE (32, r 0, r 5, .ADDI)) :=
  full (by decide) (by decide) (decode_02000293 t (noLanding e f.stable))

theorem step108 (e : Loaded c l p s) (f : At c p s t 13 108) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 108 4 .none]
      (update p t 108 4 .x5 32) ∧
    At c p s (update p t 108 4 .x5 32) 13 112 := by
  refine regStep e f (by decide) (by decide) (decoded108 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 108 4
    exact add_immediate 32 (r 0) (r 5) 0 rfl (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 108 (by decide)]
    rfl

theorem decoded112 (e : Loaded c l p s) (f : At c p s t 13 112) :
    DecodedAt c p t 112 4 (.BTYPE (36, r 5, r 18, .BGEU)) :=
  full (by decide) (by decide) (decode_02597263 t (noLanding e f.stable))

theorem decoded116 (e : Loaded c l p s) (f : At c p s t 13 116) :
    DecodedAt c p t 116 4 (.ITYPE (16, r 9, r 10, .ADDI)) :=
  full (by decide) (by decide) (decode_01048513 t (noLanding e f.stable))

theorem step116 (e : Loaded c l p s) (f : At c p s t 13 116) (x : Word) (hx : t.regs.get? .x9 = some x) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 116 4 .none]
      (update p t 116 4 .x10 (x+16)) ∧
    At c p s (update p t 116 4 .x10 (x+16)) 13 120 := by
  refine regStep e f (by decide) (by decide) (decoded116 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 116 4
    have rx := read9 u x ((read_put_other _ .nextPC .x9 _ (by decide)).trans hx)
    exact add_immediate 16 (r 9) (r 10) x rx (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 116 (by decide)]
    rfl

theorem decoded120 (e : Loaded c l p s) (f : At c p s t 13 120) :
    DecodedAt c p t 120 2 (.C_ADD (r 10, r 18)) :=
  .compressed _ (by decide) (decode_954a t (zca e f.stable))

theorem step120 (e : Loaded c l p s) (f : At c p s t 13 120) (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x18 = some y) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 120 2 .none]
      (update p t 120 2 .x10 (x+y)) ∧
    At c p s (update p t 120 2 .x10 (x+y)) 13 122 := by
  refine regStep e f (by decide) (by decide) (decoded120 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 120 2
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read18 u y ((read_put_other _ .nextPC .x18 _ (by decide)).trans hy)
    exact executeAdd u (r 10) (r 18) (r 10) x y rx ry _ (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 120 (by decide)]
    rfl

theorem decoded122 (e : Loaded c l p s) (f : At c p s t 13 122) :
    DecodedAt c p t 122 4 (.ITYPE (32, r 0, r 11, .ADDI)) :=
  full (by decide) (by decide) (decode_02000593 t (noLanding e f.stable))

theorem step122 (e : Loaded c l p s) (f : At c p s t 13 122) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 122 4 .none]
      (update p t 122 4 .x11 32) ∧
    At c p s (update p t 122 4 .x11 32) 13 126 := by
  refine regStep e f (by decide) (by decide) (decoded122 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 122 4
    exact add_immediate 32 (r 0) (r 11) 0 rfl (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 122 (by decide)]
    rfl

theorem decoded126 (e : Loaded c l p s) (f : At c p s t 13 126) :
    DecodedAt c p t 126 4 (.RTYPE (r 18, r 11, r 11, .SUB)) :=
  full (by decide) (by decide) (decode_412585b3 t (noLanding e f.stable))

theorem step126 (e : Loaded c l p s) (f : At c p s t 13 126) (x : Word) (hx : t.regs.get? .x11 = some x) (y : Word) (hy : t.regs.get? .x18 = some y) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 126 4 .none]
      (update p t 126 4 .x11 (x-y)) ∧
    At c p s (update p t 126 4 .x11 (x-y)) 13 130 := by
  refine regStep e f (by decide) (by decide) (decoded126 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 126 4
    have rx := read11 u x ((read_put_other _ .nextPC .x11 _ (by decide)).trans hx)
    have ry := read18 u y ((read_put_other _ .nextPC .x18 _ (by decide)).trans hy)
    exact executeSub u (r 11) (r 18) (r 11) x y rx ry _ (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 126 (by decide)]
    rfl

theorem decoded130 (e : Loaded c l p s) (f : At c p s t 13 130) :
    DecodedAt c p t 130 2 (.C_LI (0, r 12)) :=
  .compressed _ (by decide) (decode_4601 t (zca e f.stable))

theorem step130 (e : Loaded c l p s) (f : At c p s t 13 130) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 130 2 .none]
      (update p t 130 2 .x12 0) ∧
    At c p s (update p t 130 2 .x12 0) 13 132 := by
  refine regStep e f (by decide) (by decide) (decoded130 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 130 2
    exact add_immediate 0 (r 0) (r 12) 0 rfl (write12 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 130 (by decide)]
    rfl

theorem decoded132 (e : Loaded c l p s) (f : At c p s t 13 132) :
    DecodedAt c p t 132 4 (.ITYPE (278, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_11600893 t (noLanding e f.stable))

theorem step132 (e : Loaded c l p s) (f : At c p s t 13 132) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 132 4 .none]
      (update p t 132 4 .x17 278) ∧
    At c p s (update p t 132 4 .x17 278) 13 136 := by
  refine regStep e f (by decide) (by decide) (decoded132 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 132 4
    exact add_immediate 278 (r 0) (r 17) 0 rfl (write17 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 132 (by decide)]
    rfl

theorem decoded140 (e : Loaded c l p s) (f : At c p s t 13 140) :
    DecodedAt c p t 140 4 (.BTYPE (12, r 10, r 0, .BGE)) :=
  full (by decide) (by decide) (decode_00a05663 t (noLanding e f.stable))

theorem decoded144 (e : Loaded c l p s) (f : At c p s t 13 144) :
    DecodedAt c p t 144 2 (.C_ADD (r 18, r 10)) :=
  .compressed _ (by decide) (decode_992a t (zca e f.stable))

theorem step144 (e : Loaded c l p s) (f : At c p s t 13 144) (x : Word) (hx : t.regs.get? .x18 = some x) (y : Word) (hy : t.regs.get? .x10 = some y) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 144 2 .none]
      (update p t 144 2 .x18 (x+y)) ∧
    At c p s (update p t 144 2 .x18 (x+y)) 13 146 := by
  refine regStep e f (by decide) (by decide) (decoded144 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 144 2
    have rx := read18 u x ((read_put_other _ .nextPC .x18 _ (by decide)).trans hx)
    have ry := read10 u y ((read_put_other _ .nextPC .x10 _ (by decide)).trans hy)
    exact executeAdd u (r 18) (r 10) (r 18) x y rx ry _ (write18 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 144 (by decide)]
    rfl

theorem decoded146 (e : Loaded c l p s) (f : At c p s t 13 146) :
    DecodedAt c p t 146 2 (.C_J (-19)) :=
  .compressed _ (by decide) (decode_bfe9 t (zca e f.stable))

theorem decoded148 (e : Loaded c l p s) (f : At c p s t 13 148) :
    DecodedAt c p t 148 2 (.C_LI (0, r 10)) :=
  .compressed _ (by decide) (decode_4501 t (zca e f.stable))

theorem step148 (e : Loaded c l p s) (f : At c p s t 13 148) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 148 2 .none]
      (update p t 148 2 .x10 0) ∧
    At c p s (update p t 148 2 .x10 0) 13 150 := by
  refine regStep e f (by decide) (by decide) (decoded148 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 148 2
    exact add_immediate 0 (r 0) (r 10) 0 rfl (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 148 (by decide)]
    rfl

theorem decoded150 (e : Loaded c l p s) (f : At c p s t 13 150) :
    DecodedAt c p t 150 2 (.C_J (2)) :=
  .compressed _ (by decide) (decode_a011 t (zca e f.stable))

theorem decoded152 (e : Loaded c l p s) (f : At c p s t 13 152) :
    DecodedAt c p t 152 2 (.C_LI (9, r 10)) :=
  .compressed _ (by decide) (decode_4525 t (zca e f.stable))

theorem step152 (e : Loaded c l p s) (f : At c p s t 13 152) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 152 2 .none]
      (update p t 152 2 .x10 9) ∧
    At c p s (update p t 152 2 .x10 9) 13 154 := by
  refine regStep e f (by decide) (by decide) (decoded152 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 152 2
    exact add_immediate 9 (r 0) (r 10) 0 rfl (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 152 (by decide)]
    rfl


end Quic.ShellTime.RISCV64.ClockProof
