import Proofs.QuicShellBindRISCV64Epilogue
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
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

variable {env : ShellBind.Replies}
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
    (site : off ∈ offsets) (away : off ∉ traps .bind)
    (dec : DecodedAt c p t off width inst)
    (reg : Register) (value : RegisterType reg) (allow : reg ∈ mutableRegs)
    (nn : .nextPC ≠ reg) (ns : .x2 ≠ reg)
    (effect : (executeSite inst).run (stage p t off width) =
      .ok (.Retire_Success ()) (put (stage p t off width) reg value))
    (obs : observe .bind p t = some ev) :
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
    DecodedAt c p t 32 2 (.C_MV (r 19, r 12)) :=
  .compressed _ (by decide) (decode_89b2 t (zca e f.stable))

theorem decoded34 (e : Loaded c l p s) (f : At c p s t 13 34) :
    DecodedAt c p t 34 4 (.LOAD (8, r 9, r 5, false, 8)) :=
  full (by decide) (by decide) (decode_0084b283 t (noLanding e f.stable))

theorem decoded38 (e : Loaded c l p s) (f : At c p s t 13 38) :
    DecodedAt c p t 38 2 (.C_LI (1, r 10)) :=
  .compressed _ (by decide) (decode_4505 t (zca e f.stable))

theorem decoded40 (e : Loaded c l p s) (f : At c p s t 13 40) :
    DecodedAt c p t 40 2 (.C_LI (4, r 6)) :=
  .compressed _ (by decide) (decode_4311 t (zca e f.stable))

theorem decoded42 (e : Loaded c l p s) (f : At c p s t 13 42) :
    DecodedAt c p t 42 4 (.BTYPE (284, r 6, r 5, .BGEU)) :=
  full (by decide) (by decide) (decode_1062fe63 t (noLanding e f.stable))

theorem decoded46 (e : Loaded c l p s) (f : At c p s t 13 46) :
    DecodedAt c p t 46 2 (.C_LI (-1, r 5)) :=
  .compressed _ (by decide) (decode_52fd t (zca e f.stable))

theorem decoded48 (e : Loaded c l p s) (f : At c p s t 13 48) :
    DecodedAt c p t 48 4 (.STORE (0, r 5, r 19, 8)) :=
  full (by decide) (by decide) (decode_0059b023 t (noLanding e f.stable))

theorem decoded52 (e : Loaded c l p s) (f : At c p s t 13 52) :
    DecodedAt c p t 52 4 (.STORE (8, r 5, r 19, 8)) :=
  full (by decide) (by decide) (decode_0059b423 t (noLanding e f.stable))

theorem decoded56 (e : Loaded c l p s) (f : At c p s t 13 56) :
    DecodedAt c p t 56 4 (.STORE (16, r 0, r 19, 8)) :=
  full (by decide) (by decide) (decode_0009b823 t (noLanding e f.stable))

theorem decoded60 (e : Loaded c l p s) (f : At c p s t 13 60) :
    DecodedAt c p t 60 4 (.STORE (24, r 0, r 19, 8)) :=
  full (by decide) (by decide) (decode_0009bc23 t (noLanding e f.stable))

theorem decoded64 (e : Loaded c l p s) (f : At c p s t 13 64) :
    DecodedAt c p t 64 4 (.STORE (32, r 0, r 19, 8)) :=
  full (by decide) (by decide) (decode_0209b023 t (noLanding e f.stable))

theorem decoded68 (e : Loaded c l p s) (f : At c p s t 13 68) :
    DecodedAt c p t 68 4 (.LOAD (0, r 18, r 5, false, 8)) :=
  full (by decide) (by decide) (decode_00093283 t (noLanding e f.stable))

theorem decoded72 (e : Loaded c l p s) (f : At c p s t 13 72) :
    DecodedAt c p t 72 2 (.C_LI (2, r 10)) :=
  .compressed _ (by decide) (decode_4509 t (zca e f.stable))

theorem decoded74 (e : Loaded c l p s) (f : At c p s t 13 74) :
    DecodedAt c p t 74 2 (.C_LI (6, r 6)) :=
  .compressed _ (by decide) (decode_4319 t (zca e f.stable))

theorem decoded76 (e : Loaded c l p s) (f : At c p s t 13 76) :
    DecodedAt c p t 76 4 (.BTYPE (6, r 6, r 5, .BNE)) :=
  full (by decide) (by decide) (decode_00629363 t (noLanding e f.stable))

theorem decoded80 (e : Loaded c l p s) (f : At c p s t 13 80) :
    DecodedAt c p t 80 2 (.C_LI (10, r 10)) :=
  .compressed _ (by decide) (decode_4529 t (zca e f.stable))

theorem decoded82 (e : Loaded c l p s) (f : At c p s t 13 82) :
    DecodedAt c p t 82 4 (.UTYPE (129, r 11, .LUI)) :=
  full (by decide) (by decide) (decode_000815b7 t (noLanding e f.stable))

theorem decoded86 (e : Loaded c l p s) (f : At c p s t 13 86) :
    DecodedAt c p t 86 4 (.ITYPE (2050, r 11, r 11, .ADDI)) :=
  full (by decide) (by decide) (decode_80258593 t (noLanding e f.stable))

theorem decoded90 (e : Loaded c l p s) (f : At c p s t 13 90) :
    DecodedAt c p t 90 2 (.C_LI (0, r 12)) :=
  .compressed _ (by decide) (decode_4601 t (zca e f.stable))

theorem decoded92 (e : Loaded c l p s) (f : At c p s t 13 92) :
    DecodedAt c p t 92 4 (.ITYPE (198, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_0c600893 t (noLanding e f.stable))

theorem decoded100 (e : Loaded c l p s) (f : At c p s t 13 100) :
    DecodedAt c p t 100 2 (.C_LUI (-1, r 31)) :=
  .compressed _ (by decide) (decode_7ffd t (zca e f.stable))

theorem decoded102 (e : Loaded c l p s) (f : At c p s t 13 102) :
    DecodedAt c p t 102 2 (.C_ADDI (1, r 31)) :=
  .compressed _ (by decide) (decode_0f85 t (zca e f.stable))

theorem decoded104 (e : Loaded c l p s) (f : At c p s t 13 104) :
    DecodedAt c p t 104 4 (.BTYPE (220, r 31, r 10, .BGEU)) :=
  full (by decide) (by decide) (decode_0df57e63 t (noLanding e f.stable))

theorem decoded108 (e : Loaded c l p s) (f : At c p s t 13 108) :
    DecodedAt c p t 108 2 (.C_MV (r 20, r 10)) :=
  .compressed _ (by decide) (decode_8a2a t (zca e f.stable))

theorem decoded110 (e : Loaded c l p s) (f : At c p s t 13 110) :
    DecodedAt c p t 110 4 (.LOAD (0, r 18, r 5, false, 8)) :=
  full (by decide) (by decide) (decode_00093283 t (noLanding e f.stable))

theorem decoded114 (e : Loaded c l p s) (f : At c p s t 13 114) :
    DecodedAt c p t 114 2 (.C_LI (6, r 6)) :=
  .compressed _ (by decide) (decode_4319 t (zca e f.stable))

theorem decoded116 (e : Loaded c l p s) (f : At c p s t 13 116) :
    DecodedAt c p t 116 4 (.BTYPE (30, r 6, r 5, .BNE)) :=
  full (by decide) (by decide) (decode_00629f63 t (noLanding e f.stable))

theorem decoded120 (e : Loaded c l p s) (f : At c p s t 13 120) :
    DecodedAt c p t 120 2 (.C_LI (1, r 5)) :=
  .compressed _ (by decide) (decode_4285 t (zca e f.stable))

theorem decoded122 (e : Loaded c l p s) (f : At c p s t 13 122) :
    DecodedAt c p t 122 2 (.C_SWSP (38, r 5)) :=
  .compressed _ (by decide) (decode_cd16 t (zca e f.stable))

theorem decoded124 (e : Loaded c l p s) (f : At c p s t 13 124) :
    DecodedAt c p t 124 2 (.C_MV (r 10, r 20)) :=
  .compressed _ (by decide) (decode_8552 t (zca e f.stable))

theorem decoded126 (e : Loaded c l p s) (f : At c p s t 13 126) :
    DecodedAt c p t 126 4 (.ITYPE (41, r 0, r 11, .ADDI)) :=
  full (by decide) (by decide) (decode_02900593 t (noLanding e f.stable))

theorem decoded130 (e : Loaded c l p s) (f : At c p s t 13 130) :
    DecodedAt c p t 130 2 (.C_LI (26, r 12)) :=
  .compressed _ (by decide) (decode_4669 t (zca e f.stable))

theorem decoded132 (e : Loaded c l p s) (f : At c p s t 13 132) :
    DecodedAt c p t 132 2 (.C_ADDI4SPN (cr 5, 38)) :=
  .compressed _ (by decide) (decode_0934 t (zca e f.stable))

theorem decoded134 (e : Loaded c l p s) (f : At c p s t 13 134) :
    DecodedAt c p t 134 2 (.C_LI (4, r 14)) :=
  .compressed _ (by decide) (decode_4711 t (zca e f.stable))

theorem decoded136 (e : Loaded c l p s) (f : At c p s t 13 136) :
    DecodedAt c p t 136 4 (.ITYPE (208, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_0d000893 t (noLanding e f.stable))

theorem decoded144 (e : Loaded c l p s) (f : At c p s t 13 144) :
    DecodedAt c p t 144 2 (.C_BNEZ (81, cr 2)) :=
  .compressed _ (by decide) (decode_e14d t (zca e f.stable))

theorem decoded146 (e : Loaded c l p s) (f : At c p s t 13 146) :
    DecodedAt c p t 146 4 (.UTYPE (1024, r 5, .LUI)) :=
  full (by decide) (by decide) (decode_004002b7 t (noLanding e f.stable))

theorem decoded150 (e : Loaded c l p s) (f : At c p s t 13 150) :
    DecodedAt c p t 150 2 (.C_SWSP (38, r 5)) :=
  .compressed _ (by decide) (decode_cd16 t (zca e f.stable))

theorem decoded152 (e : Loaded c l p s) (f : At c p s t 13 152) :
    DecodedAt c p t 152 2 (.C_MV (r 10, r 20)) :=
  .compressed _ (by decide) (decode_8552 t (zca e f.stable))

theorem decoded154 (e : Loaded c l p s) (f : At c p s t 13 154) :
    DecodedAt c p t 154 2 (.C_LI (1, r 11)) :=
  .compressed _ (by decide) (decode_4585 t (zca e f.stable))

theorem decoded156 (e : Loaded c l p s) (f : At c p s t 13 156) :
    DecodedAt c p t 156 2 (.C_LI (8, r 12)) :=
  .compressed _ (by decide) (decode_4621 t (zca e f.stable))

theorem decoded158 (e : Loaded c l p s) (f : At c p s t 13 158) :
    DecodedAt c p t 158 2 (.C_ADDI4SPN (cr 5, 38)) :=
  .compressed _ (by decide) (decode_0934 t (zca e f.stable))

theorem decoded160 (e : Loaded c l p s) (f : At c p s t 13 160) :
    DecodedAt c p t 160 2 (.C_LI (4, r 14)) :=
  .compressed _ (by decide) (decode_4711 t (zca e f.stable))

theorem decoded162 (e : Loaded c l p s) (f : At c p s t 13 162) :
    DecodedAt c p t 162 4 (.ITYPE (208, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_0d000893 t (noLanding e f.stable))

theorem decoded170 (e : Loaded c l p s) (f : At c p s t 13 170) :
    DecodedAt c p t 170 2 (.C_MV (r 10, r 20)) :=
  .compressed _ (by decide) (decode_8552 t (zca e f.stable))

theorem decoded172 (e : Loaded c l p s) (f : At c p s t 13 172) :
    DecodedAt c p t 172 2 (.C_LI (1, r 11)) :=
  .compressed _ (by decide) (decode_4585 t (zca e f.stable))

theorem decoded174 (e : Loaded c l p s) (f : At c p s t 13 174) :
    DecodedAt c p t 174 2 (.C_LI (7, r 12)) :=
  .compressed _ (by decide) (decode_461d t (zca e f.stable))

theorem decoded176 (e : Loaded c l p s) (f : At c p s t 13 176) :
    DecodedAt c p t 176 2 (.C_ADDI4SPN (cr 5, 38)) :=
  .compressed _ (by decide) (decode_0934 t (zca e f.stable))

theorem decoded178 (e : Loaded c l p s) (f : At c p s t 13 178) :
    DecodedAt c p t 178 2 (.C_LI (4, r 14)) :=
  .compressed _ (by decide) (decode_4711 t (zca e f.stable))

theorem decoded180 (e : Loaded c l p s) (f : At c p s t 13 180) :
    DecodedAt c p t 180 4 (.ITYPE (208, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_0d000893 t (noLanding e f.stable))

theorem decoded188 (e : Loaded c l p s) (f : At c p s t 13 188) :
    DecodedAt c p t 188 2 (.C_MV (r 10, r 18)) :=
  .compressed _ (by decide) (decode_854a t (zca e f.stable))

theorem decoded190 (e : Loaded c l p s) (f : At c p s t 13 190) :
    DecodedAt c p t 190 2 (.C_ADDI4SPN (cr 3, 28)) :=
  .compressed _ (by decide) (decode_188c t (zca e f.stable))

theorem decoded192 (e : Loaded c l p s) (f : At c p s t 13 192) :
    DecodedAt c p t 192 2 (.C_ADDI4SPN (cr 4, 36)) :=
  .compressed _ (by decide) (decode_0910 t (zca e f.stable))

theorem decoded194 (e : Loaded c l p s) (f : At c p s t 13 194) :
    DecodedAt c p t 194 4 (.JAL (-450, r 1)) :=
  full (by decide) (by decide) (decode_e3fff0ef t (noLanding e f.stable))

theorem decoded198 (e : Loaded c l p s) (f : At c p s t 13 198) :
    DecodedAt c p t 198 2 (.C_LDSP (18, r 12)) :=
  .compressed _ (by decide) (decode_664a t (zca e f.stable))

theorem decoded200 (e : Loaded c l p s) (f : At c p s t 13 200) :
    DecodedAt c p t 200 2 (.C_MV (r 10, r 20)) :=
  .compressed _ (by decide) (decode_8552 t (zca e f.stable))

theorem decoded202 (e : Loaded c l p s) (f : At c p s t 13 202) :
    DecodedAt c p t 202 2 (.C_ADDI4SPN (cr 3, 28)) :=
  .compressed _ (by decide) (decode_188c t (zca e f.stable))

theorem decoded204 (e : Loaded c l p s) (f : At c p s t 13 204) :
    DecodedAt c p t 204 4 (.ITYPE (200, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_0c800893 t (noLanding e f.stable))

theorem decoded212 (e : Loaded c l p s) (f : At c p s t 13 212) :
    DecodedAt c p t 212 2 (.C_LUI (-1, r 31)) :=
  .compressed _ (by decide) (decode_7ffd t (zca e f.stable))

theorem decoded214 (e : Loaded c l p s) (f : At c p s t 13 214) :
    DecodedAt c p t 214 2 (.C_ADDI (1, r 31)) :=
  .compressed _ (by decide) (decode_0f85 t (zca e f.stable))

theorem decoded216 (e : Loaded c l p s) (f : At c p s t 13 216) :
    DecodedAt c p t 216 4 (.BTYPE (90, r 31, r 10, .BGEU)) :=
  full (by decide) (by decide) (decode_05f57d63 t (noLanding e f.stable))

theorem decoded220 (e : Loaded c l p s) (f : At c p s t 13 220) :
    DecodedAt c p t 220 4 (.ITYPE (32, r 0, r 5, .ADDI)) :=
  full (by decide) (by decide) (decode_02000293 t (noLanding e f.stable))

theorem decoded224 (e : Loaded c l p s) (f : At c p s t 13 224) :
    DecodedAt c p t 224 2 (.C_SWSP (36, r 5)) :=
  .compressed _ (by decide) (decode_c916 t (zca e f.stable))

theorem decoded226 (e : Loaded c l p s) (f : At c p s t 13 226) :
    DecodedAt c p t 226 2 (.C_MV (r 10, r 20)) :=
  .compressed _ (by decide) (decode_8552 t (zca e f.stable))

theorem decoded228 (e : Loaded c l p s) (f : At c p s t 13 228) :
    DecodedAt c p t 228 2 (.C_ADDI4SPN (cr 3, 28)) :=
  .compressed _ (by decide) (decode_188c t (zca e f.stable))

theorem decoded230 (e : Loaded c l p s) (f : At c p s t 13 230) :
    DecodedAt c p t 230 2 (.C_ADDI4SPN (cr 4, 36)) :=
  .compressed _ (by decide) (decode_0910 t (zca e f.stable))

theorem decoded232 (e : Loaded c l p s) (f : At c p s t 13 232) :
    DecodedAt c p t 232 4 (.ITYPE (204, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_0cc00893 t (noLanding e f.stable))

theorem decoded240 (e : Loaded c l p s) (f : At c p s t 13 240) :
    DecodedAt c p t 240 2 (.C_LUI (-1, r 31)) :=
  .compressed _ (by decide) (decode_7ffd t (zca e f.stable))

theorem decoded242 (e : Loaded c l p s) (f : At c p s t 13 242) :
    DecodedAt c p t 242 2 (.C_ADDI (1, r 31)) :=
  .compressed _ (by decide) (decode_0f85 t (zca e f.stable))

theorem decoded244 (e : Loaded c l p s) (f : At c p s t 13 244) :
    DecodedAt c p t 244 4 (.BTYPE (62, r 31, r 10, .BGEU)) :=
  full (by decide) (by decide) (decode_03f57f63 t (noLanding e f.stable))

theorem decoded248 (e : Loaded c l p s) (f : At c p s t 13 248) :
    DecodedAt c p t 248 4 (.LOAD (8, r 9, r 5, false, 8)) :=
  full (by decide) (by decide) (decode_0084b283 t (noLanding e f.stable))

theorem decoded252 (e : Loaded c l p s) (f : At c p s t 13 252) :
    DecodedAt c p t 252 4 (.ITYPE (40, r 0, r 6, .ADDI)) :=
  full (by decide) (by decide) (decode_02800313 t (noLanding e f.stable))

theorem decoded256 (e : Loaded c l p s) (f : At c p s t 13 256) :
    DecodedAt c p t 256 4 (.MUL (r 6, r 5, r 21, mulLow)) :=
  full (by decide) (by decide) (decode_02628ab3 t (noLanding e f.stable) (multiplyFeatures e f.stable).1 (multiplyFeatures e f.stable).2)

theorem decoded260 (e : Loaded c l p s) (f : At c p s t 13 260) :
    DecodedAt c p t 260 2 (.C_ADD (r 21, r 9)) :=
  .compressed _ (by decide) (decode_9aa6 t (zca e f.stable))

theorem decoded262 (e : Loaded c l p s) (f : At c p s t 13 262) :
    DecodedAt c p t 262 2 (.C_ADDI (16, r 21)) :=
  .compressed _ (by decide) (decode_0ac1 t (zca e f.stable))

theorem decoded264 (e : Loaded c l p s) (f : At c p s t 13 264) :
    DecodedAt c p t 264 4 (.STORE (0, r 20, r 21, 8)) :=
  full (by decide) (by decide) (decode_014ab023 t (noLanding e f.stable))

theorem decoded268 (e : Loaded c l p s) (f : At c p s t 13 268) :
    DecodedAt c p t 268 4 (.ITYPE (8, r 21, r 11, .ADDI)) :=
  full (by decide) (by decide) (decode_008a8593 t (noLanding e f.stable))

theorem decoded272 (e : Loaded c l p s) (f : At c p s t 13 272) :
    DecodedAt c p t 272 2 (.C_ADDI4SPN (cr 2, 28)) :=
  .compressed _ (by decide) (decode_1888 t (zca e f.stable))

theorem decoded274 (e : Loaded c l p s) (f : At c p s t 13 274) :
    DecodedAt c p t 274 4 (.JAL (-434, r 1)) :=
  full (by decide) (by decide) (decode_e4fff0ef t (noLanding e f.stable))

theorem decoded278 (e : Loaded c l p s) (f : At c p s t 13 278) :
    DecodedAt c p t 278 4 (.LOAD (8, r 9, r 5, false, 8)) :=
  full (by decide) (by decide) (decode_0084b283 t (noLanding e f.stable))

theorem decoded282 (e : Loaded c l p s) (f : At c p s t 13 282) :
    DecodedAt c p t 282 4 (.STORE (0, r 5, r 19, 8)) :=
  full (by decide) (by decide) (decode_0059b023 t (noLanding e f.stable))

theorem decoded286 (e : Loaded c l p s) (f : At c p s t 13 286) :
    DecodedAt c p t 286 2 (.C_ADDI (1, r 5)) :=
  .compressed _ (by decide) (decode_0285 t (zca e f.stable))

theorem decoded288 (e : Loaded c l p s) (f : At c p s t 13 288) :
    DecodedAt c p t 288 4 (.STORE (8, r 5, r 9, 8)) :=
  full (by decide) (by decide) (decode_0054b423 t (noLanding e f.stable))

theorem decoded292 (e : Loaded c l p s) (f : At c p s t 13 292) :
    DecodedAt c p t 292 4 (.ITYPE (8, r 19, r 11, .ADDI)) :=
  full (by decide) (by decide) (decode_00898593 t (noLanding e f.stable))

theorem decoded296 (e : Loaded c l p s) (f : At c p s t 13 296) :
    DecodedAt c p t 296 2 (.C_ADDI4SPN (cr 2, 28)) :=
  .compressed _ (by decide) (decode_1888 t (zca e f.stable))

theorem decoded298 (e : Loaded c l p s) (f : At c p s t 13 298) :
    DecodedAt c p t 298 4 (.JAL (-458, r 1)) :=
  full (by decide) (by decide) (decode_e37ff0ef t (noLanding e f.stable))

theorem decoded302 (e : Loaded c l p s) (f : At c p s t 13 302) :
    DecodedAt c p t 302 2 (.C_LI (0, r 10)) :=
  .compressed _ (by decide) (decode_4501 t (zca e f.stable))

theorem decoded304 (e : Loaded c l p s) (f : At c p s t 13 304) :
    DecodedAt c p t 304 2 (.C_J (11)) :=
  .compressed _ (by decide) (decode_a819 t (zca e f.stable))

theorem decoded306 (e : Loaded c l p s) (f : At c p s t 13 306) :
    DecodedAt c p t 306 4 (.STORE (8, r 20, r 19, 8)) :=
  full (by decide) (by decide) (decode_0149b423 t (noLanding e f.stable))

theorem decoded310 (e : Loaded c l p s) (f : At c p s t 13 310) :
    DecodedAt c p t 310 2 (.C_MV (r 10, r 20)) :=
  .compressed _ (by decide) (decode_8552 t (zca e f.stable))

theorem decoded312 (e : Loaded c l p s) (f : At c p s t 13 312) :
    DecodedAt c p t 312 4 (.ITYPE (57, r 0, r 17, .ADDI)) :=
  full (by decide) (by decide) (decode_03900893 t (noLanding e f.stable))

theorem decoded320 (e : Loaded c l p s) (f : At c p s t 13 320) :
    DecodedAt c p t 320 4 (.STORE (16, r 10, r 19, 8)) :=
  full (by decide) (by decide) (decode_00a9b823 t (noLanding e f.stable))

theorem decoded324 (e : Loaded c l p s) (f : At c p s t 13 324) :
    DecodedAt c p t 324 2 (.C_LI (0, r 10)) :=
  .compressed _ (by decide) (decode_4501 t (zca e f.stable))

theorem step28 (e : Loaded c l p s) (f : At c p s t 13 28) (x : Word) (hx : t.regs.get? .x10 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 28 2 .none]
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
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 30 2 .none]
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

theorem step32 (e : Loaded c l p s) (f : At c p s t 13 32) (x : Word) (hx : t.regs.get? .x12 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 32 2 .none]
      (update p t 32 2 .x19 x) ∧
    At c p s (update p t 32 2 .x19 x) 13 34 := by
  refine regStep e f (by decide) (by decide) (decoded32 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 32 2
    have rx := read12 u x ((read_put_other _ .nextPC .x12 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write19 u x
    have wr2 : (wX_bits (r 19) (0#64+x)).run u = .ok () (put u .x19 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 12) (r 19) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 32 (by decide)]
    rfl

theorem step34 (e : Loaded c l p s) (f : At c p s t 13 34)
    (src : t.regs.get? .x9 = some p.arg) (value : Word)
    (val : word t (plus (c.physical p.arg) 8) = value) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 34 4 (.buffer .read 8 8)]
      (update p t 34 4 .x5 value) ∧
    At c p s (update p t 34 4 .x5 value) 13 38 := by
  refine regStep e f (by decide) (by decide) (decoded34 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 34 4
    have fu := f.toSaved.nextPC 34 4
    have src' := read9 u _ ((read_put_other _ .nextPC .x9 _ (by decide)).trans src)
    change (execute_LOAD 8 (r 9) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u value)
    change (vmem_read (r 9) (8#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · rw [← val]
      exact e.contextRead u fu.stable 8 (by exact ⟨by decide,by decide⟩)
    · exact alignedOffset _ _ e.geometry.aligned (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 34 (by decide)]
    change (do let x ← t.regs.get? .x9
               pure (⟨plus p.entry 34,4,[(.read,x+8,8)]⟩ : Event)) = _
    rw [src]
    rfl

theorem step38 (e : Loaded c l p s) (f : At c p s t 13 38) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 38 2 .none]
      (update p t 38 2 .x10 1) ∧
    At c p s (update p t 38 2 .x10 1) 13 40 := by
  refine regStep e f (by decide) (by decide) (decoded38 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 38 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 1 (r 0) (r 10) 0 zero (write10 u 1)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 38 (by decide)]
    rfl

theorem step40 (e : Loaded c l p s) (f : At c p s t 13 40) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 40 2 .none]
      (update p t 40 2 .x6 4) ∧
    At c p s (update p t 40 2 .x6 4) 13 42 := by
  refine regStep e f (by decide) (by decide) (decoded40 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 40 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 4 (r 0) (r 6) 0 zero (write6 u 4)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 40 (by decide)]
    rfl

theorem jump (s : RAMMachine) (pc next : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc+sign_extend (m := 64) imm)) := by
  have edge := permit_jump s _ aligned compressed
  have zeroWrite (q : RAMMachine) : (wX_bits (r 0) next).run q = .ok () q := rfl
  simp only [execute_JAL, run_bind, run_pure, run_read _ .PC _ atPC,
    show (get_next_pc ()).run s = .ok next s from run_read _ .nextPC _ atNext, edge, zeroWrite]

def branch (p : Key) (t : RAMMachine) (off w dst : Nat) (taken : Bool) :=
  let a := stage p t off w
  put (if taken then put a .nextPC (plus p.entry dst) else a) .PC (plus p.entry dst)

theorem branchOther (p : Key) (t : RAMMachine) (off w dst : Nat) (taken : Bool)
    (reg : Register) (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) :
    (branch p t off w dst taken).regs.get? reg = t.regs.get? reg := by
  cases taken <;> simp [branch,stage,read_put_other,hp,hn]

theorem branchMemory (p : Key) (t : RAMMachine) (off w dst : Nat) (taken : Bool) :
    (branch p t off w dst taken).mem = t.mem := by
  cases taken <;> rfl


theorem take42 (e : Loaded c l p s) (f : At c p s t 13 42)
    (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x6 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 42 4 .none]
      (branch p t 42 4 326 true) ∧
    At c p s (branch p t 42 4 326 true) 13 326 := by
  let u := stage p t 42 4
  have fu := f.toSaved.nextPC 42 4
  have atPC : u.regs.get? .PC = some (plus p.entry 42) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 326 (by decide)
  have destination : plus p.entry 42 + sign_extend (m := 64) (((284)) : BitVec 13) =
      plus p.entry 326 := by
    change plus p.entry 42 + ((284) : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 326) (by decide)
  have effect : (executeSite (.BTYPE ((284), r 6, r 5, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 326)) := by
    change (execute_BTYPE (284) (r 6) (r 5) .BGEU).run u = _
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .bind p t = some ⟨plus p.entry 42,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 42 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded42 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 42 4 326 true .x2 (by decide) (by decide)).trans f.sp

theorem skip42 (e : Loaded c l p s) (f : At c p s t 13 42)
    (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x6 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 42 4 .none]
      (branch p t 42 4 46 false) ∧
    At c p s (branch p t 42 4 46 false) 13 46 := by
  let u := stage p t 42 4
  have fu := f.toSaved.nextPC 42 4
  have fv := fu
  have effect : (executeSite (.BTYPE ((284), r 6, r 5, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE (284) (r 6) (r 5) .BGEU).run u = _
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .bind p t = some ⟨plus p.entry 42,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 42 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded42 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 42 4 46 false .x2 (by decide) (by decide)).trans f.sp


end Quic.ShellUDP.Bind.RISCV64.BindProof
