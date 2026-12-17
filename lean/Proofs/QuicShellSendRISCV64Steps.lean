import Proofs.QuicShellSendRISCV64Epilogue
import Proofs.QuicShellSendFlow

noncomputable section
namespace Quic.ShellUDP.RISCV64.SendProof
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
    (site : off ∈ offsets) (away : off ∉ traps .send)
    (dec : DecodedAt c p t off width inst)
    (reg : Register) (value : RegisterType reg) (allow : reg ∈ mutableRegs)
    (nn : .nextPC ≠ reg) (ns : .x2 ≠ reg)
    (effect : (executeSite inst).run (stage p t off width) =
      .ok (.Retire_Success ()) (put (stage p t off width) reg value))
    (obs : observe .send p t = some ev) :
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

theorem decoded28 (e : Loaded c l p s) (f : At c p s t 13 28) :
    DecodedAt c p t 28 2 (.C_MV (r 9, r 10)) :=
  .compressed _ (by decide) (decode_84aa t (zca e f.stable))

theorem step28 (e : Loaded c l p s) (f : At c p s t 13 28) (x : Word) (hx : t.regs.get? .x10 = some x) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 28 2 .none]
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
    DecodedAt c p t 30 4 (.LOAD (8, r 11, r 5, false, 8)) :=
  full (by decide) (by decide) (decode_0085b283 t (noLanding e f.stable))

theorem decoded34 (e : Loaded c l p s) (f : At c p s t 13 34) :
    DecodedAt c p t 34 4 (.RTYPE (r 5, r 11, r 18, .ADD)) :=
  full (by decide) (by decide) (decode_00558933 t (noLanding e f.stable))

theorem decoded38 (e : Loaded c l p s) (f : At c p s t 13 38) :
    DecodedAt c p t 38 4 (.LOAD (16, r 11, r 6, false, 8)) :=
  full (by decide) (by decide) (decode_0105b303 t (noLanding e f.stable))

theorem decoded42 (e : Loaded c l p s) (f : At c p s t 13 42) :
    DecodedAt c p t 42 4 (.RTYPE (r 6, r 18, r 19, .ADD)) :=
  full (by decide) (by decide) (decode_006909b3 t (noLanding e f.stable))

theorem decoded46 (e : Loaded c l p s) (f : At c p s t 13 46) :
    DecodedAt c p t 46 4 (.BTYPE (88, r 19, r 18, .BGEU)) :=
  full (by decide) (by decide) (decode_05397c63 t (noLanding e f.stable))

theorem decoded50 (e : Loaded c l p s) (f : At c p s t 13 50) :
    DecodedAt c p t 50 2 (.C_MV (r 20, r 18)) :=
  .compressed _ (by decide) (decode_8a4a t (zca e f.stable))

theorem decoded52 (e : Loaded c l p s) (f : At c p s t 13 52) :
    DecodedAt c p t 52 4 (.LOAD (0, r 20, r 5, false, 8)) :=
  full (by decide) (by decide) (decode_000a3283 t (noLanding e f.stable))

theorem decoded56 (e : Loaded c l p s) (f : At c p s t 13 56) :
    DecodedAt c p t 56 2 (.C_ADD (r 18, r 5)) :=
  .compressed _ (by decide) (decode_9916 t (zca e f.stable))

theorem decoded58 (e : Loaded c l p s) (f : At c p s t 13 58) :
    DecodedAt c p t 58 4 (.LOAD (8, r 20, r 5, false, 8)) :=
  full (by decide) (by decide) (decode_008a3283 t (noLanding e f.stable))

theorem decoded62 (e : Loaded c l p s) (f : At c p s t 13 62) :
    DecodedAt c p t 62 2 (.C_LI (1, r 6)) :=
  .compressed _ (by decide) (decode_4305 t (zca e f.stable))

theorem decoded64 (e : Loaded c l p s) (f : At c p s t 13 64) :
    DecodedAt c p t 64 4 (.BTYPE (-18, r 6, r 5, .BNE)) :=
  full (by decide) (by decide) (decode_fe6297e3 t (noLanding e f.stable))

theorem decoded68 (e : Loaded c l p s) (f : At c p s t 13 68) :
    DecodedAt c p t 68 4 (.LOAD (16, r 20, r 5, false, 8)) :=
  full (by decide) (by decide) (decode_010a3283 t (noLanding e f.stable))

theorem decoded72 (e : Loaded c l p s) (f : At c p s t 13 72) :
    DecodedAt c p t 72 4 (.LOAD (8, r 9, r 6, false, 8)) :=
  full (by decide) (by decide) (decode_0084b303 t (noLanding e f.stable))

theorem decoded76 (e : Loaded c l p s) (f : At c p s t 13 76) :
    DecodedAt c p t 76 4 (.BTYPE (-30, r 6, r 5, .BGEU)) :=
  full (by decide) (by decide) (decode_fe62f1e3 t (noLanding e f.stable))

theorem decoded80 (e : Loaded c l p s) (f : At c p s t 13 80) :
    DecodedAt c p t 80 4 (.ITYPE (40, r 0, r 6, .ADDI)) :=
  full (by decide) (by decide) (decode_02800313 t (noLanding e f.stable))

theorem decoded84 (e : Loaded c l p s) (f : At c p s t 13 84) :
    DecodedAt c p t 84 4 (.MUL (r 6, r 5, r 21, mulLow)) :=
  full (by decide) (by decide) (decode_02628ab3 t (noLanding e f.stable) (multiplyFeatures e f.stable).1 (multiplyFeatures e f.stable).2)

theorem decoded88 (e : Loaded c l p s) (f : At c p s t 13 88) :
    DecodedAt c p t 88 2 (.C_ADD (r 21, r 9)) :=
  .compressed _ (by decide) (decode_9aa6 t (zca e f.stable))

theorem decoded90 (e : Loaded c l p s) (f : At c p s t 13 90) :
    DecodedAt c p t 90 4 (.LOAD (16, r 21, r 22, false, 8)) :=
  full (by decide) (by decide) (decode_010abb03 t (noLanding e f.stable))

theorem decoded94 (e : Loaded c l p s) (f : At c p s t 13 94) :
    DecodedAt c p t 94 4 (.ITYPE (24, r 20, r 10, .ADDI)) :=
  full (by decide) (by decide) (decode_018a0513 t (noLanding e f.stable))

theorem decoded98 (e : Loaded c l p s) (f : At c p s t 13 98) :
    DecodedAt c p t 98 2 (.C_ADDI4SPN (cr 3, 28)) :=
  .compressed _ (by decide) (decode_188c t (zca e f.stable))

theorem decoded100 (e : Loaded c l p s) (f : At c p s t 13 100) :
    DecodedAt c p t 100 2 (.C_ADDI4SPN (cr 4, 36)) :=
  .compressed _ (by decide) (decode_0910 t (zca e f.stable))

theorem decoded106 (e : Loaded c l p s) (f : At c p s t 13 106) :
    DecodedAt c p t 106 2 (.C_LDSP (18, r 15)) :=
  .compressed _ (by decide) (decode_67ca t (zca e f.stable))

theorem decoded108 (e : Loaded c l p s) (f : At c p s t 13 108) :
    DecodedAt c p t 108 2 (.C_MV (r 10, r 22)) :=
  .compressed _ (by decide) (decode_855a t (zca e f.stable))

theorem decoded110 (e : Loaded c l p s) (f : At c p s t 13 110) :
    DecodedAt c p t 110 4 (.ITYPE (64, r 20, r 11, .ADDI)) :=
  full (by decide) (by decide) (decode_040a0593 t (noLanding e f.stable))

theorem decoded114 (e : Loaded c l p s) (f : At c p s t 13 114) :
    DecodedAt c p t 114 4 (.LOAD (56, r 20, r 12, false, 8)) :=
  full (by decide) (by decide) (decode_038a3603 t (noLanding e f.stable))

theorem decoded118 (e : Loaded c l p s) (f : At c p s t 13 118) :
    DecodedAt c p t 118 4 (.ITYPE (64, r 0, r 13, .ADDI)) :=
  full (by decide) (by decide) (decode_04000693 t (noLanding e f.stable))

theorem decoded122 (e : Loaded c l p s) (f : At c p s t 13 122) :
    DecodedAt c p t 122 2 (.C_ADDI4SPN (cr 6, 28)) :=
  .compressed _ (by decide) (decode_1898 t (zca e f.stable))

theorem decoded124 (e : Loaded c l p s) (f : At c p s t 13 124) :
    DecodedAt c p t 124 4 (.ITYPE (206, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_0ce00893 t (noLanding e f.stable))

theorem decoded132 (e : Loaded c l p s) (f : At c p s t 13 132) :
    DecodedAt c p t 132 2 (.C_J (-43)) :=
  .compressed _ (by decide) (decode_b76d t (zca e f.stable))

theorem decoded134 (e : Loaded c l p s) (f : At c p s t 13 134) :
    DecodedAt c p t 134 2 (.C_LI (0, r 10)) :=
  .compressed _ (by decide) (decode_4501 t (zca e f.stable))

end Quic.ShellUDP.RISCV64.SendProof
