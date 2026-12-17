import Proofs.QuicShellReceiveRISCV64Epilogue
import Proofs.QuicShellReceiveFlow

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
open Quic.ShellSockaddr (OS)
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

variable {env : ShellReceive.Replies}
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
    (site : off ∈ offsets) (away : off ∉ traps .receive)
    (dec : DecodedAt c p t off width inst)
    (reg : Register) (value : RegisterType reg) (allow : reg ∈ mutableRegs)
    (nn : .nextPC ≠ reg) (ns : .x2 ≠ reg)
    (effect : (executeSite inst).run (stage p t off width) =
      .ok (.Retire_Success ()) (put (stage p t off width) reg value))
    (obs : observe .receive p t = some ev) :
    Segment (engine c p env) p.ret t [.cpu ev] (update p t off width reg value) ∧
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

theorem read21 (s : RAMMachine) (value : Address) (known : s.regs.get? .x21 = some value) :
    (rX_bits (r 21)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x21 value known]

theorem write21 (s : RAMMachine) (value : Address) :
    (wX_bits (r 21) value).run s = .ok () (put s .x21 value) := rfl

theorem read22 (s : RAMMachine) (value : Address) (known : s.regs.get? .x22 = some value) :
    (rX_bits (r 22)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x22 value known]

theorem write22 (s : RAMMachine) (value : Address) :
    (wX_bits (r 22) value).run s = .ok () (put s .x22 value) := rfl

theorem read15 (s : RAMMachine) (value : Address) (known : s.regs.get? .x15 = some value) :
    (rX_bits (r 15)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 value known]

theorem write15 (s : RAMMachine) (value : Address) :
    (wX_bits (r 15) value).run s = .ok () (put s .x15 value) := rfl

theorem read31 (s : RAMMachine) (value : Address) (known : s.regs.get? .x31 = some value) :
    (rX_bits (r 31)).run s = .ok value s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x31 value known]

theorem write31 (s : RAMMachine) (value : Address) :
    (wX_bits (r 31) value).run s = .ok () (put s .x31 value) := rfl

theorem decoded28 (e : Loaded c l p s) (f : At c p s t 13 28) :
    DecodedAt c p t 28 2 (.C_MV (r 9, r 10)) :=
  .compressed _ (by decide) (decode_84aa t (zca e f.stable))

theorem decoded30 (e : Loaded c l p s) (f : At c p s t 13 30) :
    DecodedAt c p t 30 2 (.C_MV (r 18, r 11)) :=
  .compressed _ (by decide) (decode_892e t (zca e f.stable))

theorem decoded32 (e : Loaded c l p s) (f : At c p s t 13 32) :
    DecodedAt c p t 32 2 (.C_LI (0, r 19)) :=
  .compressed _ (by decide) (decode_4981 t (zca e f.stable))

theorem decoded34 (e : Loaded c l p s) (f : At c p s t 13 34) :
    DecodedAt c p t 34 4 (.LOAD (8, r 9, r 5, false, 8)) :=
  full (by decide) (by decide) (decode_0084b283 t (noLanding e f.stable))

theorem decoded38 (e : Loaded c l p s) (f : At c p s t 13 38) :
    DecodedAt c p t 38 4 (.BTYPE (140, r 5, r 19, .BGEU)) :=
  full (by decide) (by decide) (decode_0859f663 t (noLanding e f.stable))

theorem decoded42 (e : Loaded c l p s) (f : At c p s t 13 42) :
    DecodedAt c p t 42 4 (.ITYPE (40, r 0, r 6, .ADDI)) :=
  full (by decide) (by decide) (decode_02800313 t (noLanding e f.stable))

theorem decoded46 (e : Loaded c l p s) (f : At c p s t 13 46) :
    DecodedAt c p t 46 4 (.MUL (r 6, r 19, r 5, mulLow)) :=
  full (by decide) (by decide) (decode_026982b3 t (noLanding e f.stable) (multiplyFeatures e f.stable).1 (multiplyFeatures e f.stable).2)

theorem decoded50 (e : Loaded c l p s) (f : At c p s t 13 50) :
    DecodedAt c p t 50 2 (.C_ADD (r 5, r 9)) :=
  .compressed _ (by decide) (decode_92a6 t (zca e f.stable))

theorem decoded52 (e : Loaded c l p s) (f : At c p s t 13 52) :
    DecodedAt c p t 52 4 (.LOAD (16, r 5, r 20, false, 8)) :=
  full (by decide) (by decide) (decode_0102ba03 t (noLanding e f.stable))

theorem decoded56 (e : Loaded c l p s) (f : At c p s t 13 56) :
    DecodedAt c p t 56 4 (.LOAD (0, r 18, r 5, false, 8)) :=
  full (by decide) (by decide) (decode_00093283 t (noLanding e f.stable))

theorem decoded60 (e : Loaded c l p s) (f : At c p s t 13 60) :
    DecodedAt c p t 60 4 (.LOAD (16, r 18, r 6, false, 8)) :=
  full (by decide) (by decide) (decode_01093303 t (noLanding e f.stable))

theorem decoded64 (e : Loaded c l p s) (f : At c p s t 13 64) :
    DecodedAt c p t 64 4 (.LOAD (8, r 18, r 21, false, 8)) :=
  full (by decide) (by decide) (decode_00893a83 t (noLanding e f.stable))

theorem decoded68 (e : Loaded c l p s) (f : At c p s t 13 68) :
    DecodedAt c p t 68 2 (.C_ADD (r 21, r 6)) :=
  .compressed _ (by decide) (decode_9a9a t (zca e f.stable))

theorem decoded70 (e : Loaded c l p s) (f : At c p s t 13 70) :
    DecodedAt c p t 70 4 (.RTYPE (r 21, r 5, r 5, .SUB)) :=
  full (by decide) (by decide) (decode_415282b3 t (noLanding e f.stable))

theorem decoded74 (e : Loaded c l p s) (f : At c p s t 13 74) :
    DecodedAt c p t 74 2 (.C_LUI (1, r 7)) :=
  .compressed _ (by decide) (decode_6385 t (zca e f.stable))

theorem decoded76 (e : Loaded c l p s) (f : At c p s t 13 76) :
    DecodedAt c p t 76 4 (.ITYPE (2112, r 7, r 7, .ADDI)) :=
  full (by decide) (by decide) (decode_84038393 t (noLanding e f.stable))

theorem decoded80 (e : Loaded c l p s) (f : At c p s t 13 80) :
    DecodedAt c p t 80 4 (.BTYPE (98, r 7, r 5, .BLTU)) :=
  full (by decide) (by decide) (decode_0672e163 t (noLanding e f.stable))

theorem decoded84 (e : Loaded c l p s) (f : At c p s t 13 84) :
    DecodedAt c p t 84 2 (.C_ADD (r 21, r 18)) :=
  .compressed _ (by decide) (decode_9aca t (zca e f.stable))

theorem decoded86 (e : Loaded c l p s) (f : At c p s t 13 86) :
    DecodedAt c p t 86 4 (.ITYPE (32, r 0, r 5, .ADDI)) :=
  full (by decide) (by decide) (decode_02000293 t (noLanding e f.stable))

theorem decoded90 (e : Loaded c l p s) (f : At c p s t 13 90) :
    DecodedAt c p t 90 2 (.C_SWSP (36, r 5)) :=
  .compressed _ (by decide) (decode_c916 t (zca e f.stable))

theorem decoded92 (e : Loaded c l p s) (f : At c p s t 13 92) :
    DecodedAt c p t 92 2 (.C_MV (r 10, r 20)) :=
  .compressed _ (by decide) (decode_8552 t (zca e f.stable))

theorem decoded94 (e : Loaded c l p s) (f : At c p s t 13 94) :
    DecodedAt c p t 94 4 (.ITYPE (64, r 21, r 11, .ADDI)) :=
  full (by decide) (by decide) (decode_040a8593 t (noLanding e f.stable))

theorem decoded98 (e : Loaded c l p s) (f : At c p s t 13 98) :
    DecodedAt c p t 98 2 (.C_LI (1, r 12)) :=
  .compressed _ (by decide) (decode_4605 t (zca e f.stable))

theorem decoded100 (e : Loaded c l p s) (f : At c p s t 13 100) :
    DecodedAt c p t 100 2 (.C_SLLI (11, r 12)) :=
  .compressed _ (by decide) (decode_062e t (zca e f.stable))

theorem decoded102 (e : Loaded c l p s) (f : At c p s t 13 102) :
    DecodedAt c p t 102 4 (.ITYPE (64, r 0, r 13, .ADDI)) :=
  full (by decide) (by decide) (decode_04000693 t (noLanding e f.stable))

theorem decoded106 (e : Loaded c l p s) (f : At c p s t 13 106) :
    DecodedAt c p t 106 2 (.C_ADDI4SPN (cr 6, 28)) :=
  .compressed _ (by decide) (decode_1898 t (zca e f.stable))

theorem decoded108 (e : Loaded c l p s) (f : At c p s t 13 108) :
    DecodedAt c p t 108 2 (.C_ADDI4SPN (cr 7, 36)) :=
  .compressed _ (by decide) (decode_091c t (zca e f.stable))

theorem decoded110 (e : Loaded c l p s) (f : At c p s t 13 110) :
    DecodedAt c p t 110 4 (.ITYPE (207, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_0cf00893 t (noLanding e f.stable))

theorem decoded118 (e : Loaded c l p s) (f : At c p s t 13 118) :
    DecodedAt c p t 118 2 (.C_LUI (-1, r 31)) :=
  .compressed _ (by decide) (decode_7ffd t (zca e f.stable))

theorem decoded120 (e : Loaded c l p s) (f : At c p s t 13 120) :
    DecodedAt c p t 120 2 (.C_ADDI (1, r 31)) :=
  .compressed _ (by decide) (decode_0f85 t (zca e f.stable))

theorem decoded122 (e : Loaded c l p s) (f : At c p s t 13 122) :
    DecodedAt c p t 122 4 (.BTYPE (52, r 31, r 10, .BGEU)) :=
  full (by decide) (by decide) (decode_03f57a63 t (noLanding e f.stable))

theorem decoded126 (e : Loaded c l p s) (f : At c p s t 13 126) :
    DecodedAt c p t 126 4 (.STORE (56, r 10, r 21, 8)) :=
  full (by decide) (by decide) (decode_02aabc23 t (noLanding e f.stable))

theorem decoded130 (e : Loaded c l p s) (f : At c p s t 13 130) :
    DecodedAt c p t 130 4 (.ITYPE (71, r 10, r 5, .ADDI)) :=
  full (by decide) (by decide) (decode_04750293 t (noLanding e f.stable))

theorem decoded134 (e : Loaded c l p s) (f : At c p s t 13 134) :
    DecodedAt c p t 134 4 (.ITYPE (4088, r 5, r 5, .ANDI)) :=
  full (by decide) (by decide) (decode_ff82f293 t (noLanding e f.stable))

theorem decoded138 (e : Loaded c l p s) (f : At c p s t 13 138) :
    DecodedAt c p t 138 4 (.STORE (0, r 5, r 21, 8)) :=
  full (by decide) (by decide) (decode_005ab023 t (noLanding e f.stable))

theorem decoded142 (e : Loaded c l p s) (f : At c p s t 13 142) :
    DecodedAt c p t 142 2 (.C_LI (1, r 6)) :=
  .compressed _ (by decide) (decode_4305 t (zca e f.stable))

theorem decoded144 (e : Loaded c l p s) (f : At c p s t 13 144) :
    DecodedAt c p t 144 4 (.STORE (8, r 6, r 21, 8)) :=
  full (by decide) (by decide) (decode_006ab423 t (noLanding e f.stable))

theorem decoded148 (e : Loaded c l p s) (f : At c p s t 13 148) :
    DecodedAt c p t 148 4 (.STORE (16, r 19, r 21, 8)) :=
  full (by decide) (by decide) (decode_013ab823 t (noLanding e f.stable))

theorem decoded152 (e : Loaded c l p s) (f : At c p s t 13 152) :
    DecodedAt c p t 152 4 (.LOAD (16, r 18, r 6, false, 8)) :=
  full (by decide) (by decide) (decode_01093303 t (noLanding e f.stable))

theorem decoded156 (e : Loaded c l p s) (f : At c p s t 13 156) :
    DecodedAt c p t 156 2 (.C_ADD (r 6, r 5)) :=
  .compressed _ (by decide) (decode_9316 t (zca e f.stable))

theorem decoded158 (e : Loaded c l p s) (f : At c p s t 13 158) :
    DecodedAt c p t 158 4 (.STORE (16, r 6, r 18, 8)) :=
  full (by decide) (by decide) (decode_00693823 t (noLanding e f.stable))

theorem decoded162 (e : Loaded c l p s) (f : At c p s t 13 162) :
    DecodedAt c p t 162 4 (.ITYPE (24, r 21, r 11, .ADDI)) :=
  full (by decide) (by decide) (decode_018a8593 t (noLanding e f.stable))

theorem decoded166 (e : Loaded c l p s) (f : At c p s t 13 166) :
    DecodedAt c p t 166 2 (.C_ADDI4SPN (cr 2, 28)) :=
  .compressed _ (by decide) (decode_1888 t (zca e f.stable))

theorem decoded172 (e : Loaded c l p s) (f : At c p s t 13 172) :
    DecodedAt c p t 172 2 (.C_J (-58)) :=
  .compressed _ (by decide) (decode_b771 t (zca e f.stable))

theorem decoded174 (e : Loaded c l p s) (f : At c p s t 13 174) :
    DecodedAt c p t 174 2 (.C_ADDI (1, r 19)) :=
  .compressed _ (by decide) (decode_0985 t (zca e f.stable))

theorem decoded176 (e : Loaded c l p s) (f : At c p s t 13 176) :
    DecodedAt c p t 176 2 (.C_J (-71)) :=
  .compressed _ (by decide) (decode_bf8d t (zca e f.stable))

theorem decoded178 (e : Loaded c l p s) (f : At c p s t 13 178) :
    DecodedAt c p t 178 2 (.C_LI (0, r 10)) :=
  .compressed _ (by decide) (decode_4501 t (zca e f.stable))

theorem step28 (e : Loaded c l p s) (f : At c p s t 13 28) (x : Word) (hx : t.regs.get? .x10 = some x) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 28 2 .none]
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

theorem step30 (e : Loaded c l p s) (f : At c p s t 13 30) (x : Word) (hx : t.regs.get? .x11 = some x) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 30 2 .none]
      (update p t 30 2 .x18 x) ∧
    At c p s (update p t 30 2 .x18 x) 13 32 := by
  refine regStep e f (by decide) (by decide) (decoded30 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 30 2
    have rx := read11 u x ((read_put_other _ .nextPC .x11 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write18 u x
    have wr2 : (wX_bits (r 18) (0#64+x)).run u = .ok () (put u .x18 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 11) (r 18) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 30 (by decide)]
    rfl

theorem step32 (e : Loaded c l p s) (f : At c p s t 13 32)
     :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 32 2 .none]
      (update p t 32 2 .x19 0) ∧
    At c p s (update p t 32 2 .x19 0) 13 34 := by
  refine regStep e f (by decide) (by decide) (decoded32 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 32 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 0 (r 0) (r 19) 0 zero (write19 u 0)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 32 (by decide)]
    rfl


end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
